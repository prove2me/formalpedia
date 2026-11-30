-- Prove2me | solution 1 for TriFreeEst247.Aux.tester_from_removal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:17:49.12938+00:00
-- url     : https://prove2.me/submissions/8ac1bf8c-21b4-452d-91ab-ca3b7c16c4c0

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel

open scoped ENNReal

namespace TriFreeEst247.FHTR
open TriFreeEst247.Main QAlgorithms

def chk {ι : Type} : List ι → DecisionTree ι Bool Bool → DecisionTree ι Bool Bool
  | [], _ => .leaf false
  | i :: L, cont => .node i (fun b => if b then chk L cont else cont)

def rej {ι : Type} : List (List ι) → DecisionTree ι Bool Bool
  | [] => .leaf true
  | L :: rest => chk L (rej rest)

lemma chk_eval {ι : Type} (L : List ι) (cont : DecisionTree ι Bool Bool) (o : ι → Bool) :
    (chk L cont).eval o = if L.all o then false else cont.eval o := by
  induction L with
  | nil => simp [chk, DecisionTree.eval]
  | cons i L ih =>
    simp only [chk, DecisionTree.eval, List.all_cons]
    by_cases h : o i <;> simp [h, ih]

lemma chk_queries {ι : Type} (L : List ι) (cont : DecisionTree ι Bool Bool) (o : ι → Bool) :
    (chk L cont).queries o ≤ L.length + cont.queries o := by
  induction L with
  | nil => simp [chk, DecisionTree.queries]
  | cons i L ih =>
    simp only [chk, DecisionTree.queries, List.length_cons]
    cases h : o i <;> simp <;> omega

lemma rej_eval {ι : Type} (Ls : List (List ι)) (o : ι → Bool) :
    (rej Ls).eval o = !(Ls.any (fun L => L.all o)) := by
  induction Ls with
  | nil => simp [rej, DecisionTree.eval]
  | cons L rest ih =>
    simp only [rej, chk_eval, ih, List.any_cons]
    cases L.all o <;> simp

lemma rej_queries {ι : Type} (Ls : List (List ι)) (o : ι → Bool) :
    (rej Ls).queries o ≤ (Ls.map List.length).sum := by
  induction Ls with
  | nil => simp [rej, DecisionTree.queries]
  | cons L rest ih =>
    simp only [rej, List.map_cons, List.sum_cons]
    exact (chk_queries L _ o).trans (by omega)

abbrev S (n : ℕ) := {s : Finset (Fin n) // s.card = 3}

noncomputable def seedTree {n r : ℕ} (w : Fin r → S n) : DecisionTree (Fin n × Fin n) Bool Bool :=
  rej (List.ofFn (fun i => (w i).1.offDiag.toList))

lemma seeds_nonempty {n r : ℕ} (h : 3 ≤ n) : (Finset.univ : Finset (Fin r → S n)).Nonempty := by
  have : Nonempty (S n) := by
    have hc : 0 < Fintype.card (S n) := by
      rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_pos h
    exact Fintype.card_pos_iff.mp hc
  exact Finset.univ_nonempty

noncomputable def algo (r : ℕ) : GraphAlgorithm Bool := fun n =>
  if h : 3 ≤ n then PMF.map seedTree (PMF.uniformOfFinset _ (seeds_nonempty (r := r) h))
  else PMF.pure (.leaf true)

lemma algo_bound (r : ℕ) : hasQueryBound (algo r) (6 * r) := by
  intro n t ht o
  unfold algo at ht
  split_ifs at ht with h
  · rw [PMF.support_map] at ht
    obtain ⟨w, -, rfl⟩ := ht
    refine (rej_queries _ o).trans (le_of_eq ?_)
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, Finset.length_toList, Finset.offDiag_card, (w _).2]
    simp [mul_comm]
  · rw [PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht; simp [DecisionTree.queries]

lemma map_decide_eq {q : PMF Bool} (b : Bool) :
    (q.map (fun a => decide (a = b))) true = q b := by
  rw [PMF.map_apply, tsum_fintype]
  cases b <;> simp

lemma outputProb_eq {ι κ : Type} (A : RandDecisionTree ι κ Bool) (o : ι → κ) (b : Bool) :
    outputProb A o (· = b) = (A.map (fun t => t.eval o)) b := by
  unfold outputProb
  convert map_decide_eq b

lemma map_uniform_apply {W : Type} [Fintype W] (hW : (Finset.univ : Finset W).Nonempty)
    (g : W → Bool) (b : Bool) :
    (PMF.map g (PMF.uniformOfFinset _ hW)) b =
      ((Finset.univ.filter (fun w => g w = b)).card : ℝ≥0∞) * ((Fintype.card W : ℝ≥0∞))⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFinset_apply, Finset.mem_univ, if_true, Finset.card_univ]
  simp_rw [eq_comm (a := b)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma seed_eval {n r : ℕ} (G : Graph n) (w : Fin r → S n) :
    (seedTree w).eval (graphOracle G) = true ↔ ∀ i, ¬ G.IsClique ((w i).1 : Set (Fin n)) := by
  classical
  unfold seedTree
  rw [rej_eval]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, List.all_eq_true, Finset.mem_toList, Finset.mem_offDiag, not_forall]
  constructor
  · intro h i hcl
    obtain ⟨p, ⟨hp1, hp2, hp3⟩, hp⟩ := h i
    apply hp
    simp only [graphOracle, decide_eq_true_eq]
    exact hcl hp1 hp2 hp3
  · intro h i
    have := h i
    rw [SimpleGraph.isClique_iff, Set.Pairwise] at this
    push Not at this
    obtain ⟨x, hx, y, hy, hxy, hadj⟩ := this
    refine ⟨(x, y), ⟨hx, hy, hxy⟩, ?_⟩
    simp [graphOracle, hadj]

lemma tf_of_small {n : ℕ} (G : Graph n) (hn : n < 3) : triangleFree G := by
  intro s hs
  have := Finset.card_le_univ s
  rw [hs.2, Fintype.card_fin] at this; omega

lemma dist_tf {n : ℕ} (G : Graph n) (h : triangleFree G) : distance G ≤ 0 := by
  classical
  unfold distance
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨H, -, rfl⟩
    positivity
  · exact ⟨G, h, by simp⟩

open Classical in
lemma card_true {n r : ℕ} (G : Graph n) :
    (Finset.univ.filter (fun w : Fin r → S n => (seedTree w).eval (graphOracle G) = true)).card =
      (Finset.univ.filter (fun s : S n => ¬ G.IsClique (s.1 : Set (Fin n)))).card ^ r := by
  classical
  have : Finset.univ.filter (fun w : Fin r → S n => (seedTree w).eval (graphOracle G) = true) =
      Fintype.piFinset (fun _ => Finset.univ.filter (fun s : S n => ¬ G.IsClique (s.1 : Set (Fin n)))) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, seed_eval]
  rw [this, Fintype.card_piFinset]
  simp

open Classical in
lemma card_clique {n : ℕ} (G : Graph n) :
    (Finset.univ.filter (fun s : S n => ¬ G.IsClique (s.1 : Set (Fin n)))).card + triangles G =
      n.choose 3 := by
  classical
  have h1 : (Finset.univ.filter (fun s : S n => G.IsClique (s.1 : Set (Fin n)))).card = triangles G := by
    unfold triangles
    apply Finset.card_bij (fun s _ => s.1)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [SimpleGraph.mem_cliqueFinset_iff]
      exact ⟨hs, s.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro t ht
      rw [SimpleGraph.mem_cliqueFinset_iff] at ht
      exact ⟨⟨t, ht.2⟩, by simp [ht.1], rfl⟩
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (S n))) (fun s : S n => G.IsClique (s.1 : Set (Fin n)))
  rw [Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin, h1] at h2
  omega

lemma real_bound (N T r : ℕ) (R : ℝ) (hN : 0 < N) (hTN : T ≤ N) (hR : 0 < R)
    (hT : 6 / R ≤ (T : ℝ) / N) (hr : R / 2 ≤ r) :
    3 * ((N - T : ℕ) : ℝ) ^ r ≤ (N : ℝ) ^ r := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set x : ℝ := (T : ℝ) / N with hx
  have hx0 : 0 ≤ x := by positivity
  have hsub : ((N - T : ℕ) : ℝ) = N * (1 - x) := by
    rw [Nat.cast_sub hTN, hx]; field_simp
  rw [hsub, mul_pow]
  have h1x : 0 ≤ 1 - x := by
    rw [hx, sub_nonneg, div_le_one hNr]; exact_mod_cast hTN
  have hexp : (1 - x) ^ r ≤ Real.exp (-(x * r)) := by
    calc (1 - x) ^ r ≤ Real.exp (-x) ^ r := pow_le_pow_left₀ h1x (Real.one_sub_le_exp_neg x) r
      _ = Real.exp (-(x * r)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hxr : 3 ≤ x * r := by
    calc (3 : ℝ) = 6 / R * (R / 2) := by field_simp; norm_num
      _ ≤ x * r := by gcongr
  have he3 : Real.exp (-(x * r)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (-3) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp 3
    linarith
  have hNp : (0 : ℝ) ≤ (N : ℝ) ^ r := by positivity
  nlinarith

lemma ennreal_frac {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ≥0∞) / b ≤ (c : ℝ≥0∞) / d := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_natCast c,
    ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_div_of_pos hb', ← ENNReal.ofReal_div_of_pos hd']
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ hb' hd']
  exact_mod_cast h

lemma prob_formula {n r : ℕ} (h : 3 ≤ n) (G : Graph n) (b : Bool) :
    outputProb (algo r n) (graphOracle G) (· = b) =
      ((Finset.univ.filter (fun w : Fin r → S n => (seedTree w).eval (graphOracle G) = b)).card : ℝ≥0∞)
        / ((n.choose 3) ^ r : ℕ) := by
  rw [outputProb_eq]
  unfold algo
  rw [dif_pos h, PMF.map_comp, map_uniform_apply, div_eq_mul_inv]
  congr 3
  rw [Fintype.card_fun, Fintype.card_finset_len, Fintype.card_fin, Fintype.card_fin]

end TriFreeEst247.FHTR

lemma two_thirds_le_one : (2 / 3 : ℝ≥0∞) ≤ 1 := by
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num

open TriFreeEst247.Main TriFreeEst247.FHTR QAlgorithms in
theorem solution (ε R : ℝ) (hε : 0 < ε) (hR : isRemovalBound ε R) :
    (testingComplexity ε).toENNReal ≤ ENNReal.ofReal (6 * R) := by
  classical
  have hR1 : 1 ≤ R := hR.1
  set r := ⌈R / 2⌉₊ with hr
  have hrR : (r : ℝ) ≤ R := by
    have h1 : r ≤ ⌊R⌋₊ := by
      rw [hr, Nat.ceil_le]
      by_cases h2 : R ≤ 2
      · have : (1 : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hR1)
        linarith
      · have := Nat.lt_floor_add_one R
        linarith
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  have hrR2 : R / 2 ≤ (r : ℝ) := Nat.le_ceil _
  have htest : isTester ε (algo r) := by
    intro n hn G
    by_cases h3 : 3 ≤ n
    · have hM : 0 < (n.choose 3) ^ r := pow_pos (Nat.choose_pos h3) _
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin r → S n)))
        (fun w => (seedTree w).eval (graphOracle G) = true)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_finset_len, Fintype.card_fin,
        Fintype.card_fin] at htot
      constructor
      · intro hG
        rw [prob_formula h3]
        have hall : (Finset.univ.filter
            (fun w : Fin r → S n => (seedTree w).eval (graphOracle G) = true)).card =
            (n.choose 3) ^ r := by
          rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fun,
            Fintype.card_finset_len, Fintype.card_fin, Fintype.card_fin]
          intro w _
          rw [seed_eval]
          intro i hcl
          exact hG _ ⟨hcl, (w i).2⟩
        rw [hall, ENNReal.div_self (by exact_mod_cast hM.ne') (by simp)]
        exact two_thirds_le_one
      · intro hfar
        rw [prob_formula h3]
        have hTlb := hR.2 n hn G hfar
        have hcc := card_clique (n := n) G
        have hct := card_true (r := r) G
        set N := n.choose 3
        set T := triangles G
        have hN : 0 < N := Nat.choose_pos h3
        have hTN : T ≤ N := by omega
        have hNle : (N : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
          have := Nat.choose_le_pow_div (α := ℝ) 3 n
          simpa [Nat.factorial] using this
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        have hRpos : (0 : ℝ) < R := by linarith
        have hratio : 6 / R ≤ (T : ℝ) / N := by
          have hNr : (0 : ℝ) < N := by exact_mod_cast hN
          rw [div_le_div_iff₀ hRpos hNr]
          rw [div_le_iff₀ hRpos] at hTlb
          nlinarith
        have hrb := real_bound N T r R hN hTN hRpos hratio hrR2
        have hnc : (Finset.univ.filter (fun s : S n => ¬ G.IsClique (s.1 : Set (Fin n)))).card = N - T := by
          omega
        rw [hnc] at hct
        have hct3 : 3 * (Finset.univ.filter
            (fun w : Fin r → S n => (seedTree w).eval (graphOracle G) = true)).card ≤ N ^ r := by
          rw [hct]
          have : ((3 * (N - T) ^ r : ℕ) : ℝ) ≤ ((N ^ r : ℕ) : ℝ) := by push_cast; exact hrb
          exact_mod_cast this
        have hfalse : (Finset.univ.filter
            (fun w : Fin r → S n => (seedTree w).eval (graphOracle G) = false)) =
            (Finset.univ.filter
            (fun w : Fin r → S n => ¬ (seedTree w).eval (graphOracle G) = true)) := by
          ext w; simp
        rw [hfalse]
        have h23 : (2 / 3 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) / ((3 : ℕ) : ℝ≥0∞) := by norm_num
        rw [h23]
        apply ennreal_frac (by norm_num) hM
        omega
    · have hsmall : n < 3 := by omega
      have hpure : algo r n = PMF.pure (.leaf true) := by
        unfold algo; rw [dif_neg h3]
      constructor
      · intro _
        rw [outputProb_eq, hpure, PMF.pure_map]
        simp only [DecisionTree.eval, PMF.pure_apply, if_true]
        exact two_thirds_le_one
      · intro hfar
        exfalso
        have := dist_tf G (tf_of_small G hsmall)
        linarith
  have hle : testingComplexity ε ≤ ((6 * r : ℕ) : ℕ∞) := by
    unfold testingComplexity
    exact sInf_le ⟨6 * r, rfl, algo r, algo_bound r, htest⟩
  calc (testingComplexity ε).toENNReal ≤ (((6 * r : ℕ) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hle
    _ = ENNReal.ofReal ((6 * r : ℕ) : ℝ) := by rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (6 * R) := by
      apply ENNReal.ofReal_le_ofReal; push_cast; linarith
