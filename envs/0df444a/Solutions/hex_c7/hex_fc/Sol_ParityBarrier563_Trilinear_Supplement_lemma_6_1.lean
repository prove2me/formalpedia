-- Prove2me | solution 1 for ParityBarrier563.Trilinear.Supplement.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T09:05:53.039846+00:00
-- url     : https://prove2.me/submissions/e7f85a6d-f844-4717-aa71-e191fbead8d1

import Definitions.hex_c5.hex_f4.Def_ParityBarrier563_Trilinear_Supplement_DecisionTree
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation

namespace ParityBarrier563.Trilinear.Supplement

open ParityBarrier563.Trilinear

def PBRep {V : Type} [DecidableEq V] (k : ℕ) (f : RealFn V) (r : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → ℝ) (J : Fin N → BoolFn V),
    (∀ j, IsCNF k (J j)) ∧ (∀ x, f x = ∑ j, c j * ind (J j) x) ∧ ∑ j, |c j| ≤ r

variable {V : Type} [DecidableEq V]

lemma pb_mono {k : ℕ} {f : RealFn V} {r r' : ℝ} (h : PBRep k f r) (hr : r ≤ r') :
    PBRep k f r' := by
  obtain ⟨N, c, J, h1, h2, h3⟩ := h
  exact ⟨N, c, J, h1, h2, h3.trans hr⟩

lemma pb_cnf {k : ℕ} {F : BoolFn V} (h : IsCNF k F) : PBRep k (ind F) 1 :=
  ⟨1, fun _ => 1, fun _ => F, fun _ => h, fun x => by simp, by simp⟩

lemma pb_true (k : ℕ) : IsCNF k (fun _ : V → Bool => true) :=
  ⟨∅, by simp, by simp, by simp⟩

lemma pb_neg_dnf {k : ℕ} {F : BoolFn V} (h : IsDNF k F) : IsCNF k (fun x => !F x) := by
  classical
  obtain ⟨T, -, hw, hT⟩ := h
  refine ⟨T.image (fun π => π.image (fun l => (l.1, !l.2))), le_top, ?_, ?_⟩
  · intro C hC
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hC
    unfold width
    rw [Finset.image_image]
    exact hw π hπ
  · intro x
    simp only [Bool.not_eq_true', Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro hF π hπ
      have : ¬ TermSat π x := fun ht => by
        have := (hT x).2 ⟨π, hπ, ht⟩; rw [hF] at this; exact Bool.false_ne_true this
      unfold TermSat at this; push_neg at this
      obtain ⟨l, hl, hx⟩ := this
      exact ⟨(l.1, !l.2), Finset.mem_image.2 ⟨l, hl, rfl⟩, by cases hb : l.2 <;> cases hxv : x l.1 <;> simp_all⟩
    · intro hC
      by_contra hF
      have hF' : F x = true := by simpa using hF
      obtain ⟨π, hπ, ht⟩ := (hT x).1 hF'
      obtain ⟨l', hl', hx⟩ := hC π hπ
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hl'
      have := ht l hl
      simp at hx; rw [this] at hx; simp at hx

lemma pb_dnf {k : ℕ} {F : BoolFn V} (h : IsDNF k F) : PBRep k (ind F) 2 := by
  refine ⟨2, ![1, -1], ![fun _ => true, fun x => !F x], ?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact pb_true k
    · exact pb_neg_dnf h
  · intro x; simp [Fin.sum_univ_two, ind]; cases F x <;> simp
  · simp [Fin.sum_univ_two]; norm_num

lemma pb_add {k : ℕ} {f g : RealFn V} {r s : ℝ} (hf : PBRep k f r) (hg : PBRep k g s) :
    PBRep k (fun x => f x + g x) (r + s) := by
  obtain ⟨N, c, J, h1, h2, h3⟩ := hf
  obtain ⟨M, d, K, k1, k2, k3⟩ := hg
  refine ⟨N + M, Fin.append c d, Fin.append J K, ?_, ?_, ?_⟩
  · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [h1]
    · simp [k1]
  · intro x; show f x + g x = _; rw [Fin.sum_univ_add, h2, k2]; simp
  · rw [Fin.sum_univ_add]; simp; linarith

lemma pb_lit {k : ℕ} (hk : 1 ≤ k) {f : RealFn V} {r : ℝ} (hf : PBRep k f r) (v : V) (b : Bool) :
    PBRep k (fun x => if x v = b then f x else 0) r := by
  classical
  obtain ⟨N, c, J, h1, h2, h3⟩ := hf
  refine ⟨N, c, fun j x => decide (x v = b) && J j x, ?_, ?_, h3⟩
  · intro j
    obtain ⟨F, -, hw, hF⟩ := h1 j
    refine ⟨insert {(v, b)} F, le_top, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_insert.1 hC with rfl | hC
      · simp [width]; try exact hk
      · exact hw C hC
    · intro x
      simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_insert, forall_eq_or_imp, hF x]
      simp [ClauseSat]
  · intro x
    by_cases hx : x v = b
    · simp [hx, h2 x, ind]
    · simp [hx, ind]

lemma pb_tree {k : ℕ} (hk : 1 ≤ k) : ∀ T : LeafTree V, T.GoodLeaves k →
    PBRep k (ind T.eval) ((2:ℝ)^(T.depth + 1)) := by
  intro T
  induction T with
  | leaf F =>
    intro h
    rcases h with h | h
    · exact pb_mono (pb_cnf h) (by norm_num [LeafTree.depth])
    · exact pb_mono (pb_dnf h) (by simp [LeafTree.depth])
  | query v zero one ih0 ih1 =>
    intro h
    obtain ⟨h0, h1⟩ := h
    have e : ind (LeafTree.query v zero one).eval =
        fun x => (if x v = true then ind one.eval x else 0) +
          (if x v = false then ind zero.eval x else 0) := by
      funext x; cases hx : x v <;> simp [LeafTree.eval, hx, ind]
    rw [e]
    refine pb_mono (pb_add (pb_lit hk (ih1 h1) v true) (pb_lit hk (ih0 h0) v false)) ?_
    simp only [LeafTree.depth]
    have a1 : (2:ℝ)^(one.depth+1) ≤ 2^(max zero.depth one.depth + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have a0 : (2:ℝ)^(zero.depth+1) ≤ 2^(max zero.depth one.depth + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (2:ℝ)^(1 + max zero.depth one.depth + 1) =
        2^(max zero.depth one.depth + 1) * 2 := by
      rw [← pow_succ]; ring_nf
    rw [e2]; linarith

theorem lemma_6_1' (V : Type) [Fintype V] [DecidableEq V]
    (k R : ℕ) (hk : 1 ≤ k) (F : BoolFn V) (T : LeafTree V)
    (hdepth : T.depth ≤ R) (hleaves : T.GoodLeaves k) (hF : T.eval = F) :
    sizeB k (ind F) ≤ (2 : ℝ)^(R+1) := by
  obtain ⟨N, c, J, h1, h2, h3⟩ := pb_tree hk T hleaves
  have hmem : (∑ j, |c j|) ∈ {r : ℝ | ∃ (N : ℕ) (c : Fin N → ℝ) (J : Fin N → BoolFn V),
      (∀ j, IsCNF k (J j)) ∧ (∀ x, ind F x = ∑ j, c j * ind (J j) x) ∧ r = ∑ j, |c j|} :=
    ⟨N, c, J, h1, fun x => by rw [← hF]; exact h2 x, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ (N : ℕ) (c : Fin N → ℝ) (J : Fin N → BoolFn V),
      (∀ j, IsCNF k (J j)) ∧ (∀ x, ind F x = ∑ j, c j * ind (J j) x) ∧ r = ∑ j, |c j|} := by
    refine ⟨0, ?_⟩
    rintro r ⟨N, c, J, -, -, rfl⟩
    exact Finset.sum_nonneg fun j _ => abs_nonneg _
  calc sizeB k (ind F) ≤ ∑ j, |c j| := csInf_le hbdd hmem
    _ ≤ (2:ℝ)^(T.depth + 1) := h3
    _ ≤ (2:ℝ)^(R+1) := pow_le_pow_right₀ (by norm_num) (by omega)

end ParityBarrier563.Trilinear.Supplement

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.Supplement

theorem solution (V : Type) [Fintype V] [DecidableEq V]
    (k R : ℕ) (hk : 1 ≤ k) (F : BoolFn V) (T : LeafTree V)
    (hdepth : T.depth ≤ R) (hleaves : T.GoodLeaves k) (hF : T.eval = F) :
  sizeB k (ind F) ≤ (2 : ℝ)^(R+1) := lemma_6_1' V k R hk F T hdepth hleaves hF
