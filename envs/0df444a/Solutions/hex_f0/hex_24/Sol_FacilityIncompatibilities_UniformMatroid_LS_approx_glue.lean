-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.approx_glue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:37.181726+00:00
-- url     : https://prove2.me/submissions/27756a81-372d-41ae-96c8-19d5addb04c6

import Theorems.hex_0c.hex_d1.Thm_FacilityIncompatibilities_UniformMatroid_LS_eval_spec
import Theorems.hex_1c.hex_e6.Thm_FacilityIncompatibilities_UniformMatroid_LS_parse_correct
import Theorems.hex_c1.hex_51.Thm_FacilityIncompatibilities_UniformMatroid_LS_approx_analysis
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS.GlueAux
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem list_sum_getD (l : List ℕ) : l.sum = ∑ k ∈ Finset.range l.length, l.getD k 0 := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ih]; simp [add_comm]
theorem list_sum_map_range (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ j : Fin n, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => g j) n]
  induction n with
  | zero => simp
  | succ k ih => rw [List.sum_range_succ, ih, Finset.sum_range_succ]
theorem count_true_eq (X : List Bool) :
    X.count true = ((Finset.range X.length).filter (fun i => X.getD i false = true)).card := by
  induction X with
  | nil => simp
  | cons x l ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons, ih,
      Finset.card_filter]
    cases x <;> simp
theorem count_true_fin (m : ℕ) (X : List Bool) (hX : X.length = m) :
    X.count true = (Finset.univ.filter (fun i : Fin m => X.getD i false = true)).card := by
  rw [count_true_eq, hX, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if X.getD i false = true then 1 else 0) m]
theorem mw_scale {C : Type*} (M : Matroid C) (c : ℝ) (hc : 0 ≤ c) (z : C → ℝ) :
    matroidMaxWeight M (fun j => c * z j) = c * matroidMaxWeight M z := by
  unfold matroidMaxWeight
  rw [Real.mul_iSup_of_nonneg hc]
  congr 1; funext T; rw [Finset.mul_sum]
theorem d_nonneg {C F : Type*} (I : Instance C F) (hI : I.Valid) (x y : C ⊕ F) : 0 ≤ I.d x y := by
  have h := hI.d_triangle x y x
  rw [hI.d_self, hI.d_comm y x] at h
  linarith
def prT (n m : ℕ) (dist : List ℕ) (F0 K Ni Si : ℕ) : Par := (n, m, dist, F0, K, Ni, Si)
def Xs (m : ℕ) (X : List Bool) : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => X.getD i false = true)
def sigma {n m : ℕ} (sig : List ℕ) (h : ∀ j : Fin n, sat m sig j < m) : Fin n → Fin m :=
  fun j => ⟨sat m sig j, h j⟩
theorem mem_Xs {m : ℕ} (X : List Bool) (i : Fin m) : i ∈ Xs m X ↔ X.getD i false = true := by
  simp [Xs]
theorem preimage_empty {n m : ℕ} (X : List Bool) (τ : Fin n → Fin m)
    (hτ : ∀ j, τ j ∈ Xs m X) (i : Fin m) (hi : i ∉ Xs m X) : τ ⁻¹' {i} = ∅ := by
  ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  intro h; exact hi (h ▸ hτ j)
theorem feas_iff (n m : ℕ) (dist : List ℕ) (F0 K Ni Si : ℕ) (I : Instance (Fin n) (Fin m))
    (hM : I.M.E = Set.univ) (hdl : dist.length = n * m) (X : List Bool) (hX : X.length = m) :
    I.IsFeasible (Xs m X) ↔
      feasSig (prT n m dist F0 K Ni Si) (evalCand I.M (prT n m dist F0 K Ni Si) X).1 = true := by
  rw [(eval_spec I.M hM (prT n m dist F0 K Ni Si) rfl hdl X hX).2.2.1]
  constructor
  · rintro ⟨τ, hτX, hind⟩
    refine ⟨τ, fun j => (mem_Xs X (τ j)).1 (hτX j), fun (i : Fin m) => ?_⟩
    by_cases hi : i ∈ Xs m X
    · exact hind i hi
    · have he := preimage_empty X τ hτX i hi
      show I.M.Indep (τ ⁻¹' {i})
      rw [he]; exact I.M.empty_indep
  · rintro ⟨τ, h1, h2⟩
    exact ⟨(τ : Fin n → Fin m), fun j => (mem_Xs X (τ j)).2 (h1 j), fun i _ => h2 i⟩
theorem opt_facts (n m : ℕ) (dist : List ℕ) (F0 K Ni Si : ℕ) (I : Instance (Fin n) (Fin m))
    (hI : I.Valid) (hdl : dist.length = n * m) (L : ℕ) (hL : 0 < L)
    (hD : ∀ (j : Fin n) (i : Fin m), (dget (prT n m dist F0 K Ni Si) j i : ℝ) = L * I.dist j i)
    (X : List Bool) (hX : X.length = m)
    (hfe : feasSig (prT n m dist F0 K Ni Si) (evalCand I.M (prT n m dist F0 K Ni Si) X).1 = true) :
    ∃ h : ∀ j : Fin n, sat m (evalCand I.M (prT n m dist F0 K Ni Si) X).1 j < m,
      I.IsOptAssignment (Xs m X) (sigma _ h) ∧
      (I.A (Xs m X)).toReal = I.connCost (sigma _ h) ∧
      (∃ p : Fin n → ℝ, I.connCost (sigma _ h) ≤
        ∑ j, p j - ∑ i ∈ Xs m X, matroidMaxWeight I.M (fun j => p j - I.dist j i)) ∧
      (L : ℝ) * I.connCost (sigma _ h) =
        ∑ j : Fin n, (dget (prT n m dist F0 K Ni Si) j
          (sat m (evalCand I.M (prT n m dist F0 K Ni Si) X).1 j) : ℝ) := by
  have hspec := eval_spec I.M hI.ground (prT n m dist F0 K Ni Si) rfl hdl X hX
  obtain ⟨hA, hB, hC, hCert⟩ := hspec.2.2.2 hfe
  set sig := (evalCand I.M (prT n m dist F0 K Ni Si) X).1 with hsig
  set p := (evalCand I.M (prT n m dist F0 K Ni Si) X).2 with hp
  have h : ∀ j : Fin n, sat m sig j < m := fun j => (hA j).1
  refine ⟨h, ?_⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hcostL : ∀ τ : Fin n → Fin m, (L : ℝ) * I.connCost τ =
      ∑ j : Fin n, (dget (prT n m dist F0 K Ni Si) j (τ j) : ℝ) := by
    intro τ; unfold Instance.connCost; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => (hD j (τ j)).symm)
  have hcost : (L : ℝ) * I.connCost (sigma sig h) =
      ∑ j : Fin n, (dget (prT n m dist F0 K Ni Si) j (sat m sig j) : ℝ) := hcostL _
  have hfeasσ : I.IsFeasibleAssignment (Xs m X) (sigma sig h) := by
    refine ⟨fun j => ?_, fun i _ => ?_⟩
    · simp only [Xs, Finset.mem_filter, Finset.mem_univ, true_and, sigma]; exact (hA j).2
    · have := hB i
      convert this using 1
      ext j
      simp only [sigma, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, Fin.ext_iff]
      exact Iff.rfl
  have hopt : I.IsOptAssignment (Xs m X) (sigma sig h) := by
    refine ⟨hfeasσ, fun σ' hσ' => ?_⟩
    have h1 : ∀ j, X.getD (σ' j) false = true := by
      intro j; have := hσ'.1 j; simp only [Xs, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have h2 : ∀ i, I.M.Indep (σ' ⁻¹' {i}) := by
      intro i; by_cases hi : i ∈ Xs m X
      · exact hσ'.2 i hi
      · rw [preimage_empty X σ' hσ'.1 i hi]; exact I.M.empty_indep
    have hle := hC σ' h1 h2
    have hle' : (∑ j : Fin n, (dget (prT n m dist F0 K Ni Si) j (sat m sig j) : ℝ)) ≤
        ∑ j : Fin n, (dget (prT n m dist F0 K Ni Si) j (σ' j) : ℝ) := by exact_mod_cast hle
    rw [← hcost, ← hcostL] at hle'
    exact le_of_mul_le_mul_left hle' hLpos
  have hnn : 0 ≤ I.connCost (sigma sig h) := by
    unfold Instance.connCost; exact Finset.sum_nonneg (fun j _ => d_nonneg I hI _ _)
  have hAeq : I.A (Xs m X) = ENNReal.ofReal (I.connCost (sigma sig h)) := by
    apply le_antisymm
    · exact iInf₂_le (sigma sig h) hfeasσ
    · exact le_iInf₂ (fun τ hτ => ENNReal.ofReal_le_ofReal (hopt.2 τ hτ))
  refine ⟨hopt, by rw [hAeq, ENNReal.toReal_ofReal hnn], ?_, hcost⟩
  refine ⟨fun j => (p.getD j 0 : ℝ) / L, ?_⟩
  have hmw : ∀ i : Fin m, matroidMaxWeight I.M
      (fun j : Fin n => (p.getD j 0 : ℝ) - (dget (prT n m dist F0 K Ni Si) j i : ℝ)) =
      L * matroidMaxWeight I.M (fun j => (p.getD j 0 : ℝ) / L - I.dist j i) := by
    intro i
    rw [← mw_scale I.M L hLpos.le]
    congr 1; funext j; rw [hD j i]; field_simp
  have hcert' := hCert
  simp only [prT, Par.m] at hcert'
  have hsum : (∑ i : Fin m, if X.getD i false = true then matroidMaxWeight I.M
      (fun j : Fin n => (p.getD j 0 : ℝ) - (dget (prT n m dist F0 K Ni Si) j i : ℝ)) else 0) =
      L * ∑ i ∈ Xs m X, matroidMaxWeight I.M (fun j => (p.getD j 0 : ℝ) / L - I.dist j i) := by
    rw [Xs, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hx : X.getD i false = true
    · rw [if_pos hx, if_pos hx]; exact hmw i
    · rw [if_neg hx, if_neg hx]; simp
  have key : (L : ℝ) * I.connCost (sigma sig h) ≤
      ∑ j : Fin n, (p.getD j 0 : ℝ) - L * ∑ i ∈ Xs m X,
        matroidMaxWeight I.M (fun j => (p.getD j 0 : ℝ) / L - I.dist j i) := by
    rw [hcost, ← hsum]; exact hCert
  have hdiv : ∑ j : Fin n, (p.getD j 0 : ℝ) / L = (∑ j : Fin n, (p.getD j 0 : ℝ)) / L := by
    rw [Finset.sum_div]
  rw [hdiv, le_sub_iff_add_le, le_div_iff₀ hLpos]
  nlinarith [key]
theorem score_eq (a b n m : ℕ) (dist : List ℕ) (F0 K Ni Si : ℕ) (X : List Bool) (hX : X.length = m)
    (sig : List ℕ) :
    score a b (prT n m dist F0 K Ni Si) X sig =
      b * ∑ j : Fin n, dget (prT n m dist F0 K Ni Si) j (sat m sig j) + a * F0 * (Xs m X).card := by
  unfold score
  rw [list_sum_map_range, count_true_fin m X hX]
  rfl
theorem toggle_length (m : ℕ) (S : List Bool) (c : ℕ) : (toggle m S c).length = m := by
  simp [toggle]
theorem Xs_toggle (m : ℕ) (S : List Bool) (c : Fin m) :
    Xs m (toggle m S c) = symmDiff (Xs m S) {c} := by
  ext i
  rw [mem_Xs, Finset.mem_symmDiff, mem_Xs, Finset.mem_singleton]
  have hget : (toggle m S c).getD i false = if (i : ℕ) = c then !(S.getD i false) else S.getD i false := by
    simp [toggle, List.getD_eq_getElem?_getD, i.2]
  rw [hget]
  by_cases hic : i = c
  · subst hic; cases S.getD i false <;> simp
  · have : (i : ℕ) ≠ c := fun h => hic (Fin.ext h)
    simp [this, hic]
theorem openCost_eq {n m : ℕ} (I : Instance (Fin n) (Fin m)) (f0 : ℝ) (hf : ∀ i, I.f i = f0)
    (X : Finset (Fin m)) : I.openCost X = f0 * X.card := by
  unfold Instance.openCost
  rw [Finset.sum_congr rfl (fun i _ => hf i), Finset.sum_const, nsmul_eq_mul, mul_comm]
theorem approx_core (a b n m : ℕ) (dist : List ℕ) (F0 K Ni Si : ℕ) (I : Instance (Fin n) (Fin m))
    (hI : I.Valid) (f0 : ℝ) (hf : ∀ i, I.f i = f0) (hdl : dist.length = n * m) (L : ℕ) (hL : 0 < L)
    (hD : ∀ (j : Fin n) (i : Fin m), (dget (prT n m dist F0 K Ni Si) j i : ℝ) = L * I.dist j i)
    (hF0 : (F0 : ℝ) = L * f0) (hb : 0 < b) (ha : 0 < a) (hK : 1 ≤ K)
    (Sb : List Bool) (hSb : Sb.length = m)
    (hfeS : feasSig (prT n m dist F0 K Ni Si) (evalCand I.M (prT n m dist F0 K Ni Si) Sb).1 = true)
    (hloc : ∀ c < m,
      feasSig (prT n m dist F0 K Ni Si)
          (evalCand I.M (prT n m dist F0 K Ni Si) (toggle m Sb c)).1 = false ∨
        (K - 1) * score a b (prT n m dist F0 K Ni Si) Sb
            (evalCand I.M (prT n m dist F0 K Ni Si) Sb).1 ≤
          K * score a b (prT n m dist F0 K Ni Si) (toggle m Sb c)
            (evalCand I.M (prT n m dist F0 K Ni Si) (toggle m Sb c)).1) :
    ∃ h : ∀ j : Fin n, sat m (evalCand I.M (prT n m dist F0 K Ni Si) Sb).1 j < m,
      I.IsFeasibleAssignment (Xs m Sb) (sigma _ h) ∧
      (1 - (1 / (K : ℝ)) * m * (1 + 1 / ((a : ℝ) / b)) * max 1 ((a : ℝ) / b)) *
          I.solCost (Xs m Sb) (sigma _ h) ≤
        max (1 + 2 / ((a : ℝ) / b)) (1 + (a : ℝ) / b) * I.OPT.toReal := by
  obtain ⟨h, hoptS, hAS, hcertS, hLS⟩ := opt_facts n m dist F0 K Ni Si I hI hdl L hL hD Sb hSb hfeS
  refine ⟨h, hoptS.1, ?_⟩
  have hU : I.IsUniform := fun i i' => by rw [hf i, hf i']
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hκ : (0 : ℝ) < (a : ℝ) / b := div_pos haR hbR
  have hres := approx_analysis I hI hU ((a : ℝ) / b) (1 / (K : ℝ)) hκ (by positivity) (Xs m Sb)
    (sigma _ h) hoptS hcertS ?_
  · simpa only [Fintype.card_fin] using hres
  intro i hfeasT
  set X := toggle m Sb i with hXdef
  have hXlen : X.length = m := toggle_length m Sb i
  have hXs : Xs m X = symmDiff (Xs m Sb) {i} := Xs_toggle m Sb i
  rw [← hXs] at hfeasT ⊢
  have hfeX := (feas_iff n m dist F0 K Ni Si I hI.ground hdl X hXlen).1 hfeasT
  obtain ⟨hX', hoptX, hAX, hcertX, hLX⟩ := opt_facts n m dist F0 K Ni Si I hI hdl L hL hD X hXlen hfeX
  refine ⟨by rw [hAX]; exact hcertX, ?_⟩
  rcases hloc i i.2 with hc | hc
  · rw [hfeX] at hc; exact absurd hc (by decide)
  rw [score_eq a b n m dist F0 K Ni Si Sb hSb, score_eq a b n m dist F0 K Ni Si X hXlen] at hc
  have hcR : ((K - 1 : ℕ) : ℝ) * ((b : ℝ) * (∑ j : Fin n, (dget (prT n m dist F0 K Ni Si) j
        (sat m (evalCand I.M (prT n m dist F0 K Ni Si) Sb).1 j) : ℝ)) + a * F0 * (Xs m Sb).card) ≤
      (K : ℝ) * ((b : ℝ) * (∑ j : Fin n, (dget (prT n m dist F0 K Ni Si) j
        (sat m (evalCand I.M (prT n m dist F0 K Ni Si) X).1 j) : ℝ)) + a * F0 * (Xs m X).card) := by
    exact_mod_cast hc
  rw [Nat.cast_sub hK, Nat.cast_one, ← hLS, ← hLX, hF0] at hcR
  rw [hAX, openCost_eq I f0 hf, openCost_eq I f0 hf]
  set CS := I.connCost (sigma _ h)
  set CX := I.connCost (sigma _ hX')
  set cS := ((Xs m Sb).card : ℝ)
  set cX := ((Xs m X).card : ℝ)
  have e1 : (b : ℝ) * (L * CS) + a * (L * f0) * cS = b * L * (CS + a / b * (f0 * cS)) := by
    field_simp
  have e2 : (b : ℝ) * (L * CX) + a * (L * f0) * cX = b * L * (CX + a / b * (f0 * cX)) := by
    field_simp
  rw [e1, e2] at hcR
  have hbL : (0 : ℝ) < b * L := mul_pos hbR hLR
  have h3 : ((K : ℝ) - 1) * (CS + a / b * (f0 * cS)) ≤ K * (CX + a / b * (f0 * cX)) := by
    have := hcR
    rw [show ((K : ℝ) - 1) * (b * L * (CS + a / b * (f0 * cS))) =
      (b * L) * (((K : ℝ) - 1) * (CS + a / b * (f0 * cS))) by ring,
      show (K : ℝ) * (b * L * (CX + a / b * (f0 * cX))) =
      (b * L) * ((K : ℝ) * (CX + a / b * (f0 * cX))) by ring] at this
    exact le_of_mul_le_mul_left this hbL
  have hKpos : (0 : ℝ) < K := by linarith
  rw [show (1 - 1 / (K : ℝ)) * (CS + a / b * (f0 * cS)) =
    (((K : ℝ) - 1) * (CS + a / b * (f0 * cS))) / K by field_simp]
  rw [div_le_iff₀ hKpos]
  linarith
theorem sum_getD_le (n m : ℕ) (dist : List ℕ) (hdl : dist.length = n * m) (τ : Fin n → Fin m) :
    ∑ j : Fin n, dist.getD (j * m + τ j) 0 ≤ dist.sum := by
  rw [list_sum_getD, hdl]
  have hinj : Set.InjOn (fun j : Fin n => (j : ℕ) * m + τ j) (Finset.univ : Finset (Fin n)) := by
    intro j _ j' _ hjj
    simp only at hjj
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (τ j).2
    have h1 : ((j : ℕ) * m + τ j) / m = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (τ j).2, zero_add]
    have h2 : ((j' : ℕ) * m + τ j') / m = j' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (τ j').2, zero_add]
    exact Fin.ext (by rw [← h1, ← h2, hjj])
  rw [← Finset.sum_image (f := fun k => dist.getD k 0) hinj]
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk
  obtain ⟨j, rfl⟩ := hk
  simp only [Finset.mem_range]
  have hj := j.2; have ht := (τ j).2
  nlinarith
theorem init_core (a b n m : ℕ) (dist : List ℕ) (F0 K Ni Si : ℕ) (I : Instance (Fin n) (Fin m))
    (hI : I.Valid) (hdl : dist.length = n * m) (hF : I.IsFeasible Finset.univ) :
    feasSig (prT n m dist F0 K Ni Si) (evalCand I.M (prT n m dist F0 K Ni Si) (List.replicate m true)).1 = true ∧
      score a b (prT n m dist F0 K Ni Si) (List.replicate m true)
        (evalCand I.M (prT n m dist F0 K Ni Si) (List.replicate m true)).1 ≤
        b * dist.sum + a * F0 * m := by
  have hlen : (List.replicate m true).length = m := List.length_replicate
  have hXs : Xs m (List.replicate m true) = Finset.univ := by
    ext i; rw [mem_Xs]; simp [List.getD_eq_getElem?_getD, i.2]
  have hfe : feasSig (prT n m dist F0 K Ni Si)
      (evalCand I.M (prT n m dist F0 K Ni Si) (List.replicate m true)).1 = true := by
    rw [← feas_iff n m dist F0 K Ni Si I hI.ground hdl _ hlen, hXs]; exact hF
  refine ⟨hfe, ?_⟩
  rw [score_eq a b n m dist F0 K Ni Si _ hlen, hXs, Finset.card_univ, Fintype.card_fin]
  obtain ⟨τ, hτ1, hτ2⟩ := hF
  have hspec := eval_spec I.M hI.ground (prT n m dist F0 K Ni Si) rfl hdl _ hlen
  obtain ⟨_, _, hC, _⟩ := hspec.2.2.2 hfe
  have hle := hC τ (fun j => by simp [List.getD_eq_getElem?_getD, (τ j).2])
    (fun i => hτ2 i (Finset.mem_univ _))
  have hd : ∑ j : Fin n, dget (prT n m dist F0 K Ni Si) j (τ j) = ∑ j : Fin n, dist.getD (j * m + τ j) 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [dget, prT, Par.m, Par.dist, (τ j).2]
  have h2 := sum_getD_le n m dist hdl τ
  have h3 : ∑ j : Fin n, dget (prT n m dist F0 K Ni Si) j (sat m (evalCand I.M (prT n m dist F0 K Ni Si) (List.replicate m true)).1 j) ≤ dist.sum := by
    exact le_trans hle (hd ▸ h2)
  have := Nat.mul_le_mul_left b h3
  omega
theorem final_ineq (ε κ : ℝ) (Kc m : ℕ) (hε : 0 < ε) (hκ1 : Real.sqrt 2 ≤ κ)
    (hκ2 : κ ≤ Real.sqrt 2 + ε / 2) (hKc : 2 * (3 + ε) ^ 2 / ε ≤ Kc) (sol O : ℝ) (hsol : 0 ≤ sol)
    (hO : 0 ≤ O)
    (h : (1 - (1 / ((Kc * (m + 1) : ℕ) : ℝ)) * m * (1 + 1 / κ) * max 1 κ) * sol ≤
      max (1 + 2 / κ) (1 + κ) * O) :
    sol ≤ (1 + Real.sqrt 2 + ε) * O := by
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hκ : 1 ≤ κ := le_trans hs1 hκ1
  have hκpos : 0 < κ := by linarith
  have hmax1 : max 1 κ = κ := max_eq_right hκ
  have hc : (1 + 1 / κ) * κ = κ + 1 := by field_simp
  have h2k : 2 / κ ≤ κ := by
    rw [div_le_iff₀ hκpos]
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hmax2 : max (1 + 2 / κ) (1 + κ) = 1 + κ := max_eq_right (by linarith)
  have hKcpos : (0 : ℝ) < Kc := lt_of_lt_of_le (by positivity) hKc
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hKcast : (((Kc * (m + 1) : ℕ)) : ℝ) = Kc * (m + 1) := by push_cast; ring
  have hfrac : (1 / ((Kc * (m + 1) : ℕ) : ℝ)) * m ≤ 1 / Kc := by
    rw [hKcast, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hKcpos]
    nlinarith
  rw [hmax1, hmax2] at h
  rw [mul_assoc ((1 / ((Kc * (m + 1) : ℕ) : ℝ)) * m), hc] at h
  set t := 1 - (κ + 1) / Kc
  have hκ1' : κ + 1 ≤ 3 + ε := by linarith
  have hbig : (1 + Real.sqrt 2 + ε) * (κ + 1) / Kc ≤ ε / 2 := by
    rw [div_le_iff₀ hKcpos]
    have h1 : (1 + Real.sqrt 2 + ε) * (κ + 1) ≤ (3 + ε) ^ 2 := by nlinarith
    have h2 : 2 * (3 + ε) ^ 2 ≤ Kc * ε := by rwa [div_le_iff₀ hε] at hKc
    nlinarith
  have ht : (1 + κ) ≤ (1 + Real.sqrt 2 + ε) * t := by
    have : (1 + Real.sqrt 2 + ε) * t = (1 + Real.sqrt 2 + ε) - (1 + Real.sqrt 2 + ε) * (κ + 1) / Kc := by
      simp only [t]; ring
    rw [this]; linarith
  have htpos : 0 < t := by
    have : 0 < (1 + Real.sqrt 2 + ε) * t := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  have hct : t ≤ 1 - (1 / ((Kc * (m + 1) : ℕ) : ℝ)) * m * (κ + 1) := by
    simp only [t]
    have : (1 / ((Kc * (m + 1) : ℕ) : ℝ)) * m * (κ + 1) ≤ (1 / Kc) * (κ + 1) :=
      mul_le_mul_of_nonneg_right hfrac (by linarith)
    rw [div_eq_mul_one_div (κ + 1) (Kc : ℝ)]
    linarith
  have h1 : t * sol ≤ (1 + κ) * O := le_trans (mul_le_mul_of_nonneg_right hct hsol) h
  have h2 : t * sol ≤ t * ((1 + Real.sqrt 2 + ε) * O) := by
    calc t * sol ≤ (1 + κ) * O := h1
      _ ≤ ((1 + Real.sqrt 2 + ε) * t) * O := mul_le_mul_of_nonneg_right ht hO
      _ = t * ((1 + Real.sqrt 2 + ε) * O) := by ring
  exact le_of_mul_le_mul_left h2 htpos
theorem choose_params (ε : ℝ) (hε : 0 < ε) : ∃ a b Kc : ℕ, 0 < a ∧ 0 < b ∧ 2 ≤ Kc ∧
    Real.sqrt 2 ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ Real.sqrt 2 + ε / 2 ∧ 2 * (3 + ε) ^ 2 / ε ≤ Kc := by
  set b : ℕ := ⌈2 / ε⌉₊ + 1
  set a : ℕ := ⌈Real.sqrt 2 * b⌉₊
  set Kc : ℕ := ⌈2 * (3 + ε) ^ 2 / ε⌉₊ + 2
  have hbpos : 0 < b := Nat.succ_pos _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hs : 0 < Real.sqrt 2 := by positivity
  have ha1 : Real.sqrt 2 * b ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < Real.sqrt 2 * b + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb1 : 2 / ε < b := by
    have := Nat.le_ceil (2 / ε)
    have : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) = (⌈2 / ε⌉₊ : ℝ) + 1 := by push_cast; ring
    simp only [b]; linarith
  refine ⟨a, b, Kc, ?_, hbpos, by omega, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) ha1
    exact_mod_cast this
  · rw [le_div_iff₀ hbR]; exact ha1
  · rw [div_le_iff₀ hbR]
    have : 1 ≤ ε / 2 * b := by
      rw [div_lt_iff₀ hε] at hb1; nlinarith
    nlinarith
  · have := Nat.le_ceil (2 * (3 + ε) ^ 2 / ε)
    have h2 : ((⌈2 * (3 + ε) ^ 2 / ε⌉₊ + 2 : ℕ) : ℝ) = (⌈2 * (3 + ε) ^ 2 / ε⌉₊ : ℝ) + 2 := by push_cast; ring
    simp only [Kc]; rw [h2]; linarith
end FacilityIncompatibilities.UniformMatroid.LS.GlueAux
namespace FacilityIncompatibilities.UniformMatroid.LS
open GlueAux
theorem GlueAux.hD_of_parse (n m : ℕ) (d : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℚ) (f : ℚ)
    (M : Matroid (Fin n)) (hV : ({ n := n, m := m, d := d, f := f } : EncodedInstance).toInstance M |>.Valid)
    (dist : List ℕ) (F0 K Ni Si L : ℕ)
    (hd : ∀ (j : Fin n) (i : Fin m), (dist.getD (j.val * m + i.val) 0 : ℚ) = L * |d (Sum.inl j) (Sum.inr i)|)
    (j : Fin n) (i : Fin m) :
    (dget (prT n m dist F0 K Ni Si) j i : ℝ) =
      L * (({ n := n, m := m, d := d, f := f } : EncodedInstance).toInstance M).dist j i := by
  have hnn := d_nonneg _ hV (Sum.inl j) (Sum.inr i)
  have hq : 0 ≤ d (Sum.inl j) (Sum.inr i) := by
    have : (0 : ℝ) ≤ (d (Sum.inl j) (Sum.inr i) : ℝ) := hnn
    exact_mod_cast this
  have h1 : dget (prT n m dist F0 K Ni Si) j i = dist.getD (j.val * m + i.val) 0 := by
    simp [dget, prT, Par.m, Par.dist, i.2]
  rw [h1]
  have h2 := hd j i
  rw [abs_of_nonneg hq] at h2
  have h3 : ((dist.getD (j.val * m + i.val) 0 : ℕ) : ℝ) = (((dist.getD (j.val * m + i.val) 0 : ℕ) : ℚ) : ℝ) := by
    simp
  rw [h3, h2]
  simp [Instance.dist, EncodedInstance.toInstance]
theorem init_glue (a b Kc : ℕ) (E : EncodedInstance) (M : Matroid (Fin E.n))
    (hV : (E.toInstance M).Valid) (hF : (E.toInstance M).IsFeasible Finset.univ) :
    feasSig (initFromInput a b Kc (encode E)).1
        (evalCand M (initFromInput a b Kc (encode E)).1 (List.replicate E.m true)).1 = true ∧
      score a b (initFromInput a b Kc (encode E)).1 (List.replicate E.m true)
          (evalCand M (initFromInput a b Kc (encode E)).1 (List.replicate E.m true)).1 ≤
        b * (initFromInput a b Kc (encode E)).1.dist.sum +
          a * (initFromInput a b Kc (encode E)).1.F0 * E.m := by
  obtain ⟨n, m, d, f⟩ := E
  obtain ⟨L, hL, hn, hm, hlen, hd, hf⟩ := parse_correct ⟨n, m, d, f⟩
  have e : (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1 =
      prT (parseInput (encode ⟨n, m, d, f⟩)).1 (parseInput (encode ⟨n, m, d, f⟩)).2.1
        (parseInput (encode ⟨n, m, d, f⟩)).2.2.1 (parseInput (encode ⟨n, m, d, f⟩)).2.2.2
        (Kc * ((parseInput (encode ⟨n, m, d, f⟩)).2.1 + 1))
        (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1.Niter
        (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1.Sinf := rfl
  rw [e]
  generalize (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1.Niter = Ni
  generalize (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1.Sinf = Si
  generalize parseInput (encode ⟨n, m, d, f⟩) = P at hn hm hlen hd hf ⊢
  obtain ⟨n0, m0, dist, F0⟩ := P
  dsimp only at hn hm hlen hd hf ⊢
  subst hn hm
  have := init_core a b n0 m0 dist F0 (Kc * (m0 + 1)) Ni Si
    (({ n := n0, m := m0, d := d, f := f } : EncodedInstance).toInstance M) hV hlen hF
  exact this
theorem approx_glue (ε : ℝ) (hε : 0 < ε) : ∃ a b Kc : ℕ, 2 ≤ Kc ∧
    ∀ (E : EncodedInstance) (M : Matroid (Fin E.n)), (E.toInstance M).Valid →
      (E.toInstance M).IsFeasible Finset.univ →
      ∀ Sb : List Bool, Sb.length = E.m →
        feasSig (initFromInput a b Kc (encode E)).1
          (evalCand M (initFromInput a b Kc (encode E)).1 Sb).1 = true →
        (∀ c < E.m,
          feasSig (initFromInput a b Kc (encode E)).1
              (evalCand M (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)).1 = false ∨
            ((initFromInput a b Kc (encode E)).1.K - 1) *
                score a b (initFromInput a b Kc (encode E)).1 Sb
                  (evalCand M (initFromInput a b Kc (encode E)).1 Sb).1 ≤
              (initFromInput a b Kc (encode E)).1.K *
                score a b (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)
                  (evalCand M (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)).1) →
        ∃ (S : Finset (Fin E.m)) (σ : Fin E.n → Fin E.m),
          (List.range E.m).map (fun i => Sb.getD i false) ++
              (List.range E.n).flatMap (fun j => QuantumHMMR.natCode
                ((evalCand M (initFromInput a b Kc (encode E)).1 Sb).1.getD j 0)) =
            encodeSolution S σ ∧
          (E.toInstance M).IsFeasibleAssignment S σ ∧
          ENNReal.ofReal ((E.toInstance M).solCost S σ) ≤
            ENNReal.ofReal (1 + Real.sqrt 2 + ε) * (E.toInstance M).OPT := by
  obtain ⟨a, b, Kc, ha, hb, hKc, hκ1, hκ2, hKcε⟩ := choose_params ε hε
  refine ⟨a, b, Kc, hKc, ?_⟩
  intro E M hV hF Sb hSb hfeS hloc
  obtain ⟨n, m, d, f⟩ := E
  obtain ⟨L, hL, hn, hm, hlen, hd, hf⟩ := parse_correct ⟨n, m, d, f⟩
  have e : (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1 =
      prT (parseInput (encode ⟨n, m, d, f⟩)).1 (parseInput (encode ⟨n, m, d, f⟩)).2.1
        (parseInput (encode ⟨n, m, d, f⟩)).2.2.1 (parseInput (encode ⟨n, m, d, f⟩)).2.2.2
        (Kc * ((parseInput (encode ⟨n, m, d, f⟩)).2.1 + 1))
        (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1.Niter
        (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1.Sinf := rfl
  rw [e] at hfeS hloc ⊢
  generalize (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1.Niter = Ni at hfeS hloc ⊢
  generalize (initFromInput a b Kc (encode ⟨n, m, d, f⟩)).1.Sinf = Si at hfeS hloc ⊢
  generalize parseInput (encode ⟨n, m, d, f⟩) = P at hn hm hlen hd hf hfeS hloc ⊢
  obtain ⟨n0, m0, dist, F0⟩ := P
  dsimp only at hn hm hlen hd hf hfeS hloc hSb ⊢
  subst hn hm
  set I := ({ n := n0, m := m0, d := d, f := f } : EncodedInstance).toInstance M with hIdef
  have hdl : dist.length = n0 * m0 := hlen
  have hD := GlueAux.hD_of_parse n0 m0 d f M hV dist F0 (Kc * (m0 + 1)) Ni Si L hd
  set f0 : ℝ := ((|f| : ℚ) : ℝ) with hf0def
  have hfI : ∀ i, I.f i = f0 := by
    intro i
    have h0 : (0 : ℝ) ≤ I.f i := hV.f_nonneg i
    have h1 : I.f i = (f : ℝ) := rfl
    rw [h1] at h0 ⊢
    have hq : 0 ≤ f := by exact_mod_cast h0
    rw [hf0def, abs_of_nonneg hq]
  have hF0 : (F0 : ℝ) = L * f0 := by
    have h1 : ((F0 : ℚ) : ℝ) = (((L : ℚ) * |f| : ℚ) : ℝ) := by rw [hf]
    rw [hf0def]; push_cast at h1 ⊢; exact h1
  have hK1 : 1 ≤ Kc * (m0 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨h, hfeasA, hineq⟩ := approx_core a b n0 m0 dist F0 (Kc * (m0 + 1)) Ni Si I hV f0 hfI hdl
    L hL hD hF0 hb ha hK1 Sb hSb hfeS hloc
  have hf0nn : 0 ≤ f0 := by rw [hf0def]; positivity
  have hconn : 0 ≤ I.connCost (sigma _ h) := by
    unfold Instance.connCost; exact Finset.sum_nonneg (fun j _ => d_nonneg I hV _ _)
  have hsol : 0 ≤ I.solCost (Xs m0 Sb) (sigma _ h) := by
    unfold Instance.solCost; rw [openCost_eq I f0 hfI]; positivity
  have hOPT : I.OPT ≠ ⊤ := by
    have h1 : I.OPT ≤ I.cost (Xs m0 Sb) := iInf_le _ _
    have h2 : I.A (Xs m0 Sb) ≤ ENNReal.ofReal (I.connCost (sigma _ h)) := iInf₂_le (sigma _ h) hfeasA
    have h3 : I.cost (Xs m0 Sb) < ⊤ := by
      unfold Instance.cost
      exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, lt_of_le_of_lt h2 ENNReal.ofReal_lt_top⟩
    exact ne_top_of_le_ne_top h3.ne h1
  have hfin := final_ineq ε ((a : ℝ) / b) Kc m0 hε hκ1 hκ2 hKcε _ _ hsol ENNReal.toReal_nonneg hineq
  have hlenS := (eval_spec M hV.ground (prT n0 m0 dist F0 (Kc * (m0 + 1)) Ni Si) rfl hdl Sb hSb).1
  refine ⟨Xs m0 Sb, sigma _ h, ?_, hfeasA, ?_⟩
  · unfold encodeSolution
    congr 1
    · rw [← List.map_coe_finRange_eq_range, List.map_map]
      congr 1; funext i; simp [mem_Xs]
    · rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
      congr 1; funext j
      simp only [Function.comp, sigma, sat]
      congr 1
      have hj : (j : ℕ) < (evalCand M (prT n0 m0 dist F0 (Kc * (m0 + 1)) Ni Si) Sb).1.length := by
        rw [hlenS]; exact j.2
      rw [List.getD_eq_getElem _ _ hj]
      exact (List.getD_eq_getElem _ _ hj).symm
  · calc ENNReal.ofReal (I.solCost (Xs m0 Sb) (sigma _ h))
        ≤ ENNReal.ofReal ((1 + Real.sqrt 2 + ε) * I.OPT.toReal) := ENNReal.ofReal_le_ofReal hfin
      _ = ENNReal.ofReal (1 + Real.sqrt 2 + ε) * I.OPT := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hOPT]
end FacilityIncompatibilities.UniformMatroid.LS
open FacilityIncompatibilities.UniformMatroid
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution (ε : ℝ) (hε : 0 < ε) : ∃ a b Kc : ℕ, 2 ≤ Kc ∧
    ∀ (E : EncodedInstance) (M : Matroid (Fin E.n)), (E.toInstance M).Valid →
      (E.toInstance M).IsFeasible Finset.univ →
      ∀ Sb : List Bool, Sb.length = E.m →
        feasSig (initFromInput a b Kc (encode E)).1
          (evalCand M (initFromInput a b Kc (encode E)).1 Sb).1 = true →
        (∀ c < E.m,
          feasSig (initFromInput a b Kc (encode E)).1
              (evalCand M (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)).1 = false ∨
            ((initFromInput a b Kc (encode E)).1.K - 1) *
                score a b (initFromInput a b Kc (encode E)).1 Sb
                  (evalCand M (initFromInput a b Kc (encode E)).1 Sb).1 ≤
              (initFromInput a b Kc (encode E)).1.K *
                score a b (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)
                  (evalCand M (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)).1) →
        ∃ (S : Finset (Fin E.m)) (σ : Fin E.n → Fin E.m),
          (List.range E.m).map (fun i => Sb.getD i false) ++
              (List.range E.n).flatMap (fun j => QuantumHMMR.natCode
                ((evalCand M (initFromInput a b Kc (encode E)).1 Sb).1.getD j 0)) =
            encodeSolution S σ ∧
          (E.toInstance M).IsFeasibleAssignment S σ ∧
          ENNReal.ofReal ((E.toInstance M).solCost S σ) ≤
            ENNReal.ofReal (1 + Real.sqrt 2 + ε) * (E.toInstance M).OPT := by
  apply FacilityIncompatibilities.UniformMatroid.LS.approx_glue <;> assumption
