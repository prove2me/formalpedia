-- Prove2me | solution 1 for SymBreakQGT.lemma_J_32
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:38:05.205175+00:00
-- url     : https://prove2.me/submissions/04584f70-1017-4b7a-aaa5-a9644a162361

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock
import Definitions.hex_cf.hex_3f.Def_SymBreakQGT_Excitation

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

open SymBreakQGT OneHalfDeFinetti

namespace J32Aux

variable {D : ℕ}

/-- The `diag(μ)`-energy `Σ_c μ_{x_c}` of a basis label `x` of `H^{⊗n}`. -/
noncomputable def energy (μ : Fin D → ℝ) {lam : Fin D → ℕ} (x : SlotIdx lam) : ℝ :=
  ∑ c, μ (x c)

/-- Vectors supported on the basis labels satisfying `P`. -/
def suppSub {lam : Fin D → ℕ} (P : SlotIdx lam → Prop) : Submodule ℂ (SlotIdx lam → ℂ) where
  carrier := {v | ∀ x, ¬ P x → v x = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp [ha x hx, hb x hx]
  zero_mem' := by
    intro x _
    rfl
  smul_mem' := by
    intro c a ha x hx
    simp [ha x hx]

lemma mem_suppSub {lam : Fin D → ℕ} (P : SlotIdx lam → Prop) (v : SlotIdx lam → ℂ) :
    v ∈ suppSub P ↔ ∀ x, ¬ P x → v x = 0 := Iff.rfl

lemma suppSub_mono {lam : Fin D → ℕ} {P Q : SlotIdx lam → Prop} (h : ∀ x, P x → Q x) :
    suppSub P ≤ suppSub Q := by
  intro v hv x hx
  exact hv x (fun hP => hx (h x hP))

lemma dpi_mulVec_ne_zero {lam : Fin D → ℕ} (X : Matrix (Fin D) (Fin D) ℂ)
    (v : SlotIdx lam → ℂ) (x : SlotIdx lam) (h : (dpi lam X *ᵥ v) x ≠ 0) :
    ∃ y : SlotIdx lam, ∃ c : Cell lam, v y ≠ 0 ∧ X (x c) (y c) ≠ 0 ∧
      ∀ c', c' ≠ c → x c' = y c' := by
  classical
  unfold Matrix.mulVec dotProduct at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [dpi, Matrix.of_apply] at hy
  rw [Finset.sum_mul] at hy
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  refine ⟨y, c, ?_, ?_, ?_⟩
  · intro h0
    apply hc
    simp [h0]
  · intro h0
    apply hc
    simp [h0]
  · intro c' hc'
    by_contra hne
    apply hc
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ _⟩) (by simp [hne])]
    simp

lemma energy_diff (μ : Fin D → ℝ) {lam : Fin D → ℕ} (x y : SlotIdx lam) (c : Cell lam)
    (h : ∀ c', c' ≠ c → x c' = y c') : energy μ x - energy μ y = μ (x c) - μ (y c) := by
  unfold energy
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · intro c' _ hc'
    rw [h c' hc']
    ring
  · intro hc
    exact absurd (Finset.mem_univ c) hc

lemma dpi_lAlg_mem {μ : Fin D → ℝ} {lam : Fin D → ℕ} (E : ℝ) (L : Matrix (Fin D) (Fin D) ℂ)
    (hL : L ∈ lAlg μ) (v : SlotIdx lam → ℂ) (hv : v ∈ suppSub (fun x => energy μ x = E)) :
    dpi lam L *ᵥ v ∈ suppSub (fun x => energy μ x = E) := by
  have hL' : ∀ i j, μ i ≠ μ j → L i j = 0 := hL
  intro x hx
  by_contra h
  obtain ⟨y, c, hy, hLc, hxy⟩ := dpi_mulVec_ne_zero L v x h
  have hyE : energy μ y = E := by
    by_contra hne
    exact hy (hv y hne)
  have hμ : μ (x c) = μ (y c) := by
    by_contra hne
    exact hLc (hL' _ _ hne)
  apply hx
  have := energy_diff μ x y c hxy
  linarith

lemma dpi_lower {μ : Fin D → ℝ} {lam : Fin D → ℕ} (E : ℝ) (X : Matrix (Fin D) (Fin D) ℂ)
    (hX : ∀ a b, X a b ≠ 0 → μ a < μ b)
    (v : SlotIdx lam → ℂ) (hv : v ∈ suppSub (fun x => energy μ x ≤ E)) :
    dpi lam X *ᵥ v ∈ suppSub (fun x => energy μ x < E) := by
  intro x hx
  by_contra h
  obtain ⟨y, c, hy, hXc, hxy⟩ := dpi_mulVec_ne_zero X v x h
  have hyE : energy μ y ≤ E := by
    by_contra hne
    exact hy (hv y hne)
  have hμ := hX _ _ hXc
  apply hx
  have := energy_diff μ x y c hxy
  linarith

lemma Lmat_lower {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : JMode μ → ℂ) :
    ∀ a b, Lmat μ lam x a b ≠ 0 → μ a < μ b := by
  intro a b h
  unfold Lmat at h
  rw [Matrix.sum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, Matrix.single_apply] at hj
  by_cases hab : j.1.2 = a ∧ j.1.1 = b
  · obtain ⟨h1, h2⟩ := hab
    rw [← h1, ← h2]
    exact j.2
  · simp [hab] at hj

lemma hwVec_col {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : SlotIdx lam) (j : ℕ)
    (hdet : (colMat lam x j).det ≠ 0) :
    ∑ a : Fin D, (if h : (a, j) ∈ cells lam then μ (x ⟨(a, j), h⟩) - μ a else 0) = 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin D → Fin D,
      ∀ a, f a = if h : (a, j) ∈ cells lam then x ⟨(a, j), h⟩ else a := ⟨_, fun a => rfl⟩
  have hM : colMat lam x j = Matrix.of (fun a b => if f a = b then (1 : ℂ) else 0) := by
    ext a b
    by_cases h : (a, j) ∈ cells lam
    · simp [colMat, hf, h]
    · simp [colMat, hf, h]
  have hinj : Function.Injective f := by
    intro a a' hfa
    by_contra hne
    apply hdet
    rw [hM]
    apply Matrix.det_zero_of_row_eq hne
    ext b
    simp [hfa]
  have hbij : Function.Bijective f := hinj.bijective_of_finite
  have hsum : ∑ a, μ (f a) = ∑ a, μ a := Function.Bijective.sum_comp hbij μ
  calc ∑ a : Fin D, (if h : (a, j) ∈ cells lam then μ (x ⟨(a, j), h⟩) - μ a else 0)
      = ∑ a, (μ (f a) - μ a) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : (a, j) ∈ cells lam
        · simp [hf, h]
        · simp [hf, h]
    _ = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]

lemma hwVec_energy {μ : Fin D → ℝ} {lam : Fin D → ℕ} (x : SlotIdx lam) (hx : hwVec lam x ≠ 0) :
    energy μ x = ∑ c : Cell lam, μ c.1.1 := by
  classical
  have hcol : ∀ j ∈ Finset.range (∑ i, lam i),
      ∑ a : Fin D, (if h : (a, j) ∈ cells lam then μ (x ⟨(a, j), h⟩) - μ a else 0) = 0 := by
    intro j hj
    apply hwVec_col x j
    unfold hwVec at hx
    exact Finset.prod_ne_zero_iff.mp hx j hj
  let F : Fin D × ℕ → ℝ := fun p => if h : p ∈ cells lam then μ (x ⟨p, h⟩) - μ p.1 else 0
  have h1 : ∑ c : Cell lam, (μ (x c) - μ c.1.1) = ∑ p ∈ cells lam, F p := by
    rw [← Finset.sum_coe_sort (cells lam) F]
    apply Finset.sum_congr rfl
    intro c _
    simp [F, c.2]
  have h2 : ∑ p ∈ cells lam, F p = ∑ p ∈ (Finset.univ ×ˢ Finset.range (∑ i, lam i)), F p := by
    apply Finset.sum_subset
    · intro p hp
      unfold cells at hp
      exact (Finset.mem_filter.mp hp).1
    · intro p _ hp
      simp [F, hp]
  have key : ∑ c : Cell lam, (μ (x c) - μ c.1.1) = 0 := by
    rw [h1, h2, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    exact hcol j hj
  unfold energy
  rw [Finset.sum_sub_distrib] at key
  linarith

lemma Elam_le {μ : Fin D → ℝ} {lam : Fin D → ℕ} :
    Elam μ lam ≤ suppSub (fun x => energy μ x = ∑ c : Cell lam, μ c.1.1) := by
  unfold Elam
  rw [Submodule.span_le]
  rintro u ⟨Ls, hLs, rfl⟩
  induction Ls with
  | nil =>
    simp only [opWord, List.map_nil, List.prod_nil, Matrix.one_mulVec]
    intro x hx
    unfold vlam
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : hwVec lam x = 0
    · simp [h]
    · exact absurd (hwVec_energy x h) hx
  | cons L Ls ih =>
    simp only [opWord, List.map_cons, List.prod_cons]
    rw [← Matrix.mulVec_mulVec]
    apply dpi_lAlg_mem _ L (hLs L (List.mem_cons_self ..))
    exact ih (fun L' hL' => hLs L' (List.mem_cons_of_mem _ hL'))

lemma list_prod_lower {lam : Fin D → ℕ} (Le Lt : Submodule ℂ (SlotIdx lam → ℂ)) (hLt : Lt ≤ Le)
    (l : List (Matrix (SlotIdx lam) (SlotIdx lam) ℂ)) (hl : ∀ M ∈ l, ∀ v ∈ Le, M *ᵥ v ∈ Lt)
    (hne : l ≠ []) (v : SlotIdx lam → ℂ) (hv : v ∈ Le) : l.prod *ᵥ v ∈ Lt := by
  induction l with
  | nil => exact absurd rfl hne
  | cons M l ih =>
    rw [List.prod_cons, ← Matrix.mulVec_mulVec]
    apply hl M (List.mem_cons_self ..)
    by_cases hl' : l = []
    · subst hl'
      simpa using hv
    · exact hLt (ih (fun M' hM' => hl M' (List.mem_cons_of_mem _ hM')) hl')

lemma chainC_lower {μ : Fin D → ℝ} {lam : Fin D → ℕ} (E : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (α : Fin k → JMode μ) (v : SlotIdx lam → ℂ) (hv : v ∈ suppSub (fun x => energy μ x ≤ E)) :
    chainC μ lam α *ᵥ v ∈ suppSub (fun x => energy μ x < E) := by
  unfold chainC
  apply list_prod_lower _ _ (suppSub_mono (fun x hx => le_of_lt hx))
  · intro M hM w hw
    rw [List.mem_ofFn] at hM
    obtain ⟨i, rfl⟩ := hM
    exact dpi_lower E _ (Lmat_lower _) w hw
  · intro h
    rw [List.ofFn_eq_nil_iff] at h
    omega
  · exact hv

lemma vinner_zero {μ : Fin D → ℝ} {lam : Fin D → ℕ} (E : ℝ) (a b : SlotIdx lam → ℂ)
    (ha : a ∈ suppSub (fun x => energy μ x = E)) (hb : b ∈ suppSub (fun x => energy μ x < E)) :
    vinner a b = 0 ∧ vinner b a = 0 := by
  constructor
  · unfold vinner
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : energy μ x = E
    · rw [hb x (by show ¬ (energy μ x < E); rw [h]; exact lt_irrefl E)]
      simp
    · rw [ha x h]
      simp
  · unfold vinner
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : energy μ x = E
    · rw [hb x (by show ¬ (energy μ x < E); rw [h]; exact lt_irrefl E)]
      simp
    · rw [ha x h]
      simp

end J32Aux

theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n, ∀ N : ℕ, 1 ≤ N → ∀ r : ℕ, 1 ≤ r → ∀ (ξ : TensK μ lam 0) (ψ : TensK μ lam r), InE μ lam ξ →
      InE μ lam ψ → IsSymT ψ →
      vinner (Vexc μ lam 0 ξ) (Vexc μ lam r ψ) = 0 ∧ vinner (Vexc μ lam r ψ) (Vexc μ lam 0 ξ) = 0 := by
  refine Filter.Eventually.of_forall ?_
  intro n lam _ N _ r hr ξ ψ hξ hψ _
  have ha : Vexc μ lam 0 ξ ∈
      J32Aux.suppSub (fun x => J32Aux.energy μ x = ∑ c : Cell lam, μ c.1.1) := by
    unfold Vexc
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro β _
    have h1 : chainC μ lam β = 1 := by simp [chainC]
    rw [h1, Matrix.one_mulVec]
    exact J32Aux.Elam_le (hξ β)
  have hb : Vexc μ lam r ψ ∈
      J32Aux.suppSub (fun x => J32Aux.energy μ x < ∑ c : Cell lam, μ c.1.1) := by
    unfold Vexc
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro β _
    apply J32Aux.chainC_lower _ hr β
    exact J32Aux.suppSub_mono (fun x hx => le_of_eq hx) (J32Aux.Elam_le (hψ β))
  exact J32Aux.vinner_zero _ _ _ ha hb
