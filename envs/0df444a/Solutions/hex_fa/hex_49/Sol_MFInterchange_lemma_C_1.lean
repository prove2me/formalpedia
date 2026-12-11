-- Prove2me | solution 1 for MFInterchange.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:31:36.0924+00:00
-- url     : https://prove2.me/submissions/086282d0-e1c3-4156-9eff-c372f981ce28

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20

import Theorems.hex_d5.hex_3b.Thm_MixedCloning_Optimal_spechtSpace_finrank

import Theorems.hex_43.hex_36.Thm_MixedCloning_Optimal_hook_content_formula

import Theorems.hex_49.hex_81.Thm_QAlgorithms_Papers_Independent_Next46_P26_hookLengthFormula

open MFInterchange Matrix Finset
open QAlgorithms QAlgorithms.Schur
namespace InterchangePort

/-- Trace of a physical isotypic projector in terms of both Schur–Weyl factors. -/
theorem isotypic_dimension {d n : ℕ} (lam : Omega d n) :
    (Pi lam).trace = (dimV lam : ℂ) * (dimW lam : ℂ) := by
  classical
  have hl : leftRegular (1 : Equiv.Perm (Fin n)) = 1 := by
    ext x y
    simp [leftRegular, Matrix.one_apply]
  have char : spechtCharacter lam 1 = (dimW lam : ℂ) := by
    rw [spechtCharacter, hl, Matrix.one_mul]
    let W := spechtSpace lam
    let B := EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ
    have proj : LinearMap.IsProj W W.starProjection.toLinearMap :=
      ⟨W.starProjection_apply_mem, fun x hx => W.starProjection_eq_self_iff.mpr hx⟩
    have ht := proj.trace
    rw [LinearMap.trace_eq_matrix_trace ℂ B.toBasis] at ht
    change (spechtProjection lam).trace = (Module.finrank ℂ W : ℂ)
    rw [← ht]
    apply congrArg Matrix.trace
    ext x y
    simp [spechtProjection, LinearMap.toMatrix_apply, B, W, QAlgorithms.ket,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_repr]
  have h := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.2.2.2.2 (1 : Equiv.Perm (Fin n))
  have h1 : tensorPermutation d n 1 = 1 := by ext x y; rfl
  simpa only [h1, Matrix.one_mul, char,Pi,dimV] using h

end InterchangePort

noncomputable section
open QAlgorithms QAlgorithms.Schur MFInterchange
namespace InterchangePort
attribute [local instance] Classical.propDecidable

/-- The physical Schur dimension is exactly the number of its semistandard
fillings. Evaluate the public Keyl–Werner character formula at the identity. -/
theorem dimV_tableaux {d n : ℕ} (lam : Omega d n) :
    dimV lam = (Finset.univ.filter (IsSemistandardFilling lam)).card := by
  classical
  have hk : piKron n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    ext x y
    simp [piKron, Matrix.one_apply, Finset.prod_boole, funext_iff]
  have hp : polynomialRepresentation lam 1 = LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp only [polynomialRepresentation,hk,LinearMap.comp_apply,Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe,LinearMap.id_apply]
    have hlin : Matrix.toEuclideanLin (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) = LinearMap.id := by
      ext w i
      simp
    rw [hlin]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
  have h := KWSpectrum.Estimator.eq_20 lam 1 (one_mem _) (fun _ => 1)
  simp [hp, schurPolynomial, LinearMap.trace_id] at h
  exact_mod_cast h

end InterchangePort

noncomputable section
open MFInterchange QAlgorithms.Schur MixedCloning.Optimal
open QAlgorithms.Papers.Independent
namespace InterchangePort
attribute [local instance] Classical.propDecidable

private theorem schurCount_eq_dimV {d n : ℕ} (lam : Omega d n) :
    schurCount lam.val d = dimV lam := by
  rw [dimV_tableaux]
  classical
  have eq : IsSSYT lam.val d = IsSemistandardFilling lam := by
    funext T
    apply propext
    constructor
    · rintro ⟨hr,hc⟩ a b
      exact ⟨fun h hh => hr a b h hh.le, hc a b⟩
    · intro h
      refine ⟨?_,fun a b => (h a b).2⟩
      intro a b hi hj
      rcases eq_or_lt_of_le hj with he | ht
      · have e : a = b := Subtype.ext (Prod.ext hi he)
        simpa only [e] using (le_refl (T b))
      · exact (h a b).1 hi ht
  unfold schurCount
  rw [eq]
  exact Fintype.card_subtype _

private theorem dimW_spechtDim {d n : ℕ} (lam : Omega d n) : dimW lam = spechtDim lam.val := by
  let L : Omega n n := ⟨lam.val,lam.property.1,by
    calc
      _ = (lam.val.col 0).card := lam.val.colLen_eq_card
      _ ≤ lam.val.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := lam.property.1⟩
  exact MixedCloning.Optimal.spechtSpace_finrank n L

private abbrev Standard (L : YoungDiagram) := {T : Cell L → Fin L.card // Function.Bijective T ∧
    (∀ a b : Cell L, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
    (∀ a b : Cell L, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)}

private abbrev InverseStandard (L : YoungDiagram) := {T : Fin L.card → Cell L //
    Dependency50.P31.IsTableau L (fun i => (T i).val)}

private def invStd (L : YoungDiagram) (T : Standard L) : InverseStandard L := by
  let e := Equiv.ofBijective T.val T.property.1
  refine ⟨e.symm,?_,?_,?_,?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · ext c
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact (e.symm i).property
    · intro hc
      obtain ⟨i,hi⟩ := e.symm.surjective ⟨c,hc⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  · intro i j hr hc
    exact (e.apply_symm_apply i) ▸ (e.apply_symm_apply j) ▸ T.property.2.1 (e.symm i) (e.symm j) hr hc
  · intro i j hc hr
    exact (e.apply_symm_apply i) ▸ (e.apply_symm_apply j) ▸ T.property.2.2 (e.symm i) (e.symm j) hc hr

private theorem inv_bij {L : YoungDiagram} (T : InverseStandard L) : Function.Bijective T.val := by
  refine ⟨fun i j h => T.property.1 (congrArg Subtype.val h),?_⟩
  intro c
  have hc := c.property
  have hmem : c.val ∈ Finset.univ.image (fun i => (T.val i).val) :=
    (congrArg (fun A : Finset (ℕ × ℕ) => c.val ∈ A) T.property.2.1).mpr hc
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i,Subtype.ext hi⟩

private def forwardStd (L : YoungDiagram) (T : InverseStandard L) : Standard L := by
  let e := Equiv.ofBijective T.val (inv_bij T)
  refine ⟨e.symm,e.symm.bijective,?_,?_⟩
  · intro a b hr hc
    apply T.property.2.2.1
    · change (e (e.symm a)).val.1 = (e (e.symm b)).val.1
      simpa only [e.apply_symm_apply] using hr
    · change (e (e.symm a)).val.2 < (e (e.symm b)).val.2
      simpa only [e.apply_symm_apply] using hc
  · intro a b hc hr
    apply T.property.2.2.2
    · change (e (e.symm a)).val.2 = (e (e.symm b)).val.2
      simpa only [e.apply_symm_apply] using hc
    · change (e (e.symm a)).val.1 < (e (e.symm b)).val.1
      simpa only [e.apply_symm_apply] using hr

private theorem standard_count_eq (L : YoungDiagram) : spechtDim L = Next46.P26.tableauCount L := by
  apply Fintype.card_congr
  refine ⟨invStd L,forwardStd L,?_,?_⟩
  · intro T
    apply Subtype.ext
    let e := Equiv.ofBijective T.val T.property.1
    let f := Equiv.ofBijective (invStd L T).val (inv_bij _)
    funext x
    change f.symm x = e x
    apply f.injective
    exact (f.apply_symm_apply x).trans (e.symm_apply_apply x).symm
  · intro T
    apply Subtype.ext
    let e := Equiv.ofBijective T.val (inv_bij _)
    let f := Equiv.ofBijective (forwardStd L T).val (forwardStd L T).property.1
    funext x
    change f.symm x = e x
    apply f.injective
    exact (f.apply_symm_apply x).trans (e.symm_apply_apply x).symm

private theorem count_hook_eq (L : YoungDiagram) (z : ℕ × ℕ) (hz : z ∈ L.cells) :
    Next46.P26.hook L z = hook L z := by
  classical
  let arm := L.cells.filter fun x => x.1 = z.1 ∧ z.2 < x.2
  let leg := L.cells.filter fun x => x.2 = z.2 ∧ z.1 < x.1
  have ha : z ∉ arm := by simp [arm]
  have hl : z ∉ leg := by simp [leg]
  have hdis : Disjoint arm leg := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    have hr := (Finset.mem_filter.mp hc).2.1
    have hs := (Finset.mem_filter.mp hd).2.2
    omega
  have hset : (L.cells.filter fun x => (x.1 = z.1 ∧ z.2 ≤ x.2) ∨
      (x.2 = z.2 ∧ z.1 < x.1)) = insert z (arm ∪ leg) := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_filter,arm,leg]
    constructor
    · rintro ⟨hx,h | h⟩
      · rcases eq_or_lt_of_le h.2 with e | e
        · exact Or.inl (Prod.ext h.1 e.symm)
        · exact Or.inr (Or.inl ⟨hx,h.1,e⟩)
      · exact Or.inr (Or.inr ⟨hx,h⟩)
    · rintro (rfl | ⟨hx,hr,hs⟩ | ⟨hx,hc,hr⟩)
      · exact ⟨hz,Or.inl ⟨rfl,le_rfl⟩⟩
      · exact ⟨hx,Or.inl ⟨hr,hs.le⟩⟩
      · exact ⟨hx,Or.inr ⟨hc,hr⟩⟩
  unfold hook
  rw [hset,Finset.card_insert_of_notMem (by simp [ha,hl]),Finset.card_union_of_disjoint hdis]
  change 1+arm.card+leg.card = _
  omega

/-- Physical Schur and Specht dimensions in the same hook convention. -/
theorem physical_hook_dimensions {d n : ℕ} (lam : Omega d n) :
    (dimV lam : ℝ) = ∏ c ∈ lam.val.cells, ((d : ℝ)+(content c : ℝ)) / hook lam.val c ∧
    (dimW lam : ℝ) = (n.factorial : ℝ) / ∏ c ∈ lam.val.cells, (hook lam.val c : ℝ) := by
  constructor
  · rw [←schurCount_eq_dimV]
    exact MixedCloning.Optimal.hook_content_formula d lam.val lam.property.2
  · rw [dimW_spechtDim,standard_count_eq]
    have h := Next46.P26.hookLengthFormula lam.val
    unfold Next46.P26.hookProduct at h
    rw [lam.property.1] at h
    have hp : (∏ z ∈ lam.val.cells, (Next46.P26.hook lam.val z : ℚ)) =
        ∏ z ∈ lam.val.cells, (hook lam.val z : ℚ) :=
      Finset.prod_congr rfl fun z hz => by rw [count_hook_eq lam.val z hz]
    rw [hp] at h
    have hc := congrArg (fun x : ℚ => (x : ℝ)) h
    push_cast at hc
    exact hc

end InterchangePort

/-! The row hook and content identities specialize the beta-number identity in
TauCeti.Combinatorics.Young.HookLength.BetaNumbers to MixedCloning's hook.
The finite-set proof and factorial products use the accepted Prove2Me proof of
MixedCloning.Optimal.hook_content_formula (helpers hook_eq, E1, E2). -/

namespace InterchangePort.HookRows
open Finset MixedCloning.Optimal

private theorem mem_cells_iff {μ : YoungDiagram} (i j : ℕ) :
    (i,j) ∈ μ.cells ↔ j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen

theorem mem_cells_iff_col {μ : YoungDiagram} (i j : ℕ) : (i, j) ∈ μ.cells ↔ i < μ.colLen j := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]

theorem hook_eq (L : YoungDiagram) (i k : ℕ) :
    hook L (i, k) = (L.rowLen i - k) + (L.colLen k - (i + 1)) := by
  have e : hook L (i, k) =
      ((Ico k (L.rowLen i)).image (fun j => (i, j)) ∪
        (Ioo i (L.colLen k)).image (fun r => (r, k))).card := by
    unfold hook
    congr 1
    ext ⟨a, b⟩
    rw [mem_filter, mem_union, mem_image, mem_image]
    simp only [mem_Ico, mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, h⟩
      rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact Or.inl ⟨b, ⟨h2, (mem_cells_iff _ _).mp hm⟩, rfl, rfl⟩
      · exact Or.inr ⟨a, ⟨h2, (mem_cells_iff_col _ _).mp hm⟩, rfl, rfl⟩
    · rintro (⟨j, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨r, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨(mem_cells_iff _ _).mpr h2, Or.inl ⟨rfl, h1⟩⟩
      · exact ⟨(mem_cells_iff_col _ _).mpr h2, Or.inr ⟨rfl, h1⟩⟩
  rw [e, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, Nat.card_Ico,
    Nat.card_Ioo]
  · omega
  · intro a _ b _ h; simpa using h
  · intro a _ b _ h; simpa using h
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨r, hr, hr'⟩ := mem_image.mp hx'
    simp only [Prod.mk.injEq] at hr'
    simp only [mem_Ioo] at hr
    omega

/-- Row sums `ℓ_j = λ_j + d - 1 - j` as a function of `j : ℕ`. -/
def ellN (d : ℕ) (L : YoungDiagram) (j : ℕ) : ℕ := L.rowLen j + (d - 1 - j)

theorem factorial_mul_prod (m n : ℕ) :
    (∏ k ∈ range n, (m + 1 + k)) * m.factorial = (m + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_right_comm, ih, show m + (n+1) = (m + n) + 1 by omega,
      Nat.factorial_succ]
    ring

theorem prod_Ioo_sub (i d : ℕ) : ∏ j ∈ Ioo i d, (j - i) = (d - 1 - i).factorial := by
  rw [← Ico_add_one_left_eq_Ioo, prod_Ico_eq_prod_range]
  have : ∀ k ∈ range (d - (i+1)), (i + 1 + k - i) = k + 1 := by intro k _; omega
  rw [prod_congr rfl this, prod_range_add_one_eq_factorial]
  congr 1
  omega

/-- First identity: `∏_{k<λ_i}(d-i+k) · ∏_{i<j<d}(j-i) = ℓ_i!`. -/
theorem content_row_factorial (d : ℕ) (L : YoungDiagram) (i : ℕ) (hi : i < d) :
    (∏ k ∈ range (L.rowLen i), (d - i + k)) * ∏ j ∈ Ioo i d, (j - i) =
      (ellN d L i).factorial := by
  rw [prod_Ioo_sub]
  have := factorial_mul_prod (d - 1 - i) (L.rowLen i)
  have e : ∀ k ∈ range (L.rowLen i), d - i + k = d - 1 - i + 1 + k := by intro k _; omega
  rw [prod_congr rfl e, this, ellN]
  congr 1
  omega

/-- Second identity (hook lemma): `∏_{k<λ_i} h(i,k) · ∏_{i<j<d}(ℓ_i-ℓ_j) = ℓ_i!`. -/
theorem hook_row_factorial (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d) (i : ℕ) (hi : i < d) :
    (∏ k ∈ range (L.rowLen i), hook L (i, k)) * ∏ j ∈ Ioo i d, (ellN d L i - ellN d L j) =
      (ellN d L i).factorial := by
  unfold height at hL
  set lam := L.rowLen i with hlam
  -- basic facts
  have hcol : ∀ k, k < lam → i < L.colLen k ∧ L.colLen k ≤ d := by
    intro k hk
    have h1 : (i, k) ∈ L.cells := (mem_cells_iff _ _).mpr hk
    have h2 := (mem_cells_iff_col _ _).mp h1
    have h3 := L.colLen_anti 0 k (Nat.zero_le _)
    exact ⟨h2, by omega⟩
  have hrow : ∀ j, i < j → L.rowLen j ≤ lam := fun j hj => L.rowLen_anti i j hj.le
  set A := (range lam).image (fun k => hook L (i, k)) with hA
  set B := (Ioo i d).image (fun j => ellN d L i - ellN d L j) with hB
  have injA : Set.InjOn (fun k => hook L (i, k)) (range lam) := by
    intro a ha b hb h
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only [hook_eq] at h
    have h1 := hcol a ha
    have h2 := hcol b hb
    rcases lt_trichotomy a b with hab | hab | hab
    · have := L.colLen_anti a b hab.le; omega
    · exact hab
    · have := L.colLen_anti b a hab.le; omega
  have injB : Set.InjOn (fun j => ellN d L i - ellN d L j) (Ioo i d) := by
    intro a ha b hb h
    simp only [coe_Ioo, Set.mem_Ioo] at ha hb
    simp only [ellN] at h
    have h1 := hrow a ha.1
    have h2 := hrow b hb.1
    rcases lt_trichotomy a b with hab | hab | hab
    · have := L.rowLen_anti a b hab.le; omega
    · exact hab
    · have := L.rowLen_anti b a hab.le; omega
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hx'
    rw [mem_range] at hk
    rw [mem_Ioo] at hj
    rw [hook_eq] at hj'
    simp only [ellN] at hj'
    have h1 := hcol k hk
    have h2 := hrow j hj.1
    by_cases hkj : k < L.rowLen j
    · have : (j, k) ∈ L.cells := (mem_cells_iff _ _).mpr hkj
      have := (mem_cells_iff_col _ _).mp this
      omega
    · have : (j, k) ∉ L.cells := fun h => hkj ((mem_cells_iff _ _).mp h)
      have : ¬ j < L.colLen k := fun h => this ((mem_cells_iff_col _ _).mpr h)
      omega
  have hsub : A ∪ B ⊆ Icc 1 (ellN d L i) := by
    intro x hx
    rw [mem_Icc]
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hk
      rw [hook_eq, ellN]
      have := hcol k hk
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [mem_Ioo] at hj
      simp only [ellN]
      have := hrow j hj.1
      omega
  have hcard : (A ∪ B).card = ellN d L i := by
    rw [card_union_of_disjoint hdisj, card_image_of_injOn injA, card_image_of_injOn injB,
      card_range, Nat.card_Ioo, ellN]
    omega
  have heq : A ∪ B = Icc 1 (ellN d L i) := by
    apply eq_of_subset_of_card_le hsub
    rw [hcard, Nat.card_Icc]
    omega
  have hprod : ∏ x ∈ A ∪ B, x = (ellN d L i).factorial := by
    rw [heq, ← prod_Ico_id_eq_factorial, ← Ico_add_one_right_eq_Icc]
  rw [prod_union hdisj, prod_image injA, prod_image injB] at hprod
  exact hprod


end InterchangePort.HookRows

noncomputable section
namespace InterchangePort
open Finset MFInterchange MixedCloning.Optimal HookRows

private theorem product_later {d : ℕ} (i : Fin d) (f : ℕ → ℝ) :
    (∏ j : Fin d, if i < j then f j.val else 1) = ∏ j ∈ Ioo i.val d, f j := by
  rw [←prod_filter]
  have h : univ.filter (fun j : Fin d => i < j) = Ioi i := by ext; simp
  rw [h,←Fin.map_valEmbedding_Ioi,prod_map]
  rfl

private theorem product_over_cells {d n : ℕ} (lam : Omega d n) (f : ℕ × ℕ → ℝ) :
    ∏ c ∈ lam.val.cells, f c = ∏ i : Fin d, ∏ k ∈ range (rows lam i), f (i.val,k) := by
  change _ = ∏ i : Fin d, (fun a => ∏ k ∈ range (lam.val.rowLen a), f (a,k)) i.val
  rw [Fin.prod_univ_eq_prod_range (fun a => ∏ k ∈ range (lam.val.rowLen a), f (a,k)) d]
  apply prod_finset_product
  rintro ⟨i,j⟩
  simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_rowLen,mem_range]
  constructor
  · intro hj
    have hm := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
    exact ⟨hm.trans_le ((lam.val.colLen_anti 0 j (Nat.zero_le _)).trans lam.property.2),hj⟩
  · exact And.right

private theorem shifted_factorial (m k : ℕ) :
    (m.factorial : ℝ) * ∏ j ∈ Icc 1 k, ((m : ℝ)+j) = ((m+k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k+1), ←mul_assoc, ih]
    rw [show m + (k+1) = (m+k)+1 by omega,Nat.factorial_succ]
    push_cast
    ring

private theorem quotient_identity {A B C D H R F z : ℝ} (hF : F ≠ 0)
    (cb : C*B=F) (ha : H*A=F) (rd : R*D=F) :
    (C/H)*(z/H) = (z/R)*(A^2 / (B*D)) := by
  have a := right_ne_zero_of_mul (ha.trans_ne hF)
  have b := right_ne_zero_of_mul (cb.trans_ne hF)
  have r := left_ne_zero_of_mul (rd.trans_ne hF)
  rw [show C=F/B from (eq_div_iff b).2 cb,show H=F/A from (eq_div_iff a).2 ha,
    show D=F/R from (eq_div_iff r).2 ((mul_comm _ _).trans rd)]
  field_simp

/-- Exact physical Young-isotypic trace in the row normalization of Eq. (C.4). -/
theorem exact_young_dimension {d n : ℕ} (lam : Omega d n) :
    Matrix.trace (Pi lam) =
      ((((n.factorial : ℝ) / ∏ i : Fin d, ((rows lam i).factorial : ℝ)) * p1p2 lam : ℝ) : ℂ) := by
  classical
  let A (i : Fin d) : ℝ := ∏ j : Fin d, if i < j then
    ((rows lam i : ℝ)-rows lam j+j.val-i.val) else 1
  let B (i : Fin d) : ℝ := ∏ j : Fin d, if i < j then (j.val : ℝ)-i.val else 1
  let D (i : Fin d) : ℝ := ∏ r ∈ Icc 1 (d-1-i.val), ((rows lam i : ℝ)+r)
  let C (i : Fin d) : ℝ := ∏ k ∈ range (rows lam i), ((d : ℝ)+(content (i.val,k) : ℝ))
  let H (i : Fin d) : ℝ := ∏ k ∈ range (rows lam i), (hook lam.val (i.val,k) : ℝ)
  let R (i : Fin d) : ℝ := (rows lam i).factorial
  let F (i : Fin d) : ℝ := (ellN d lam.val i.val).factorial
  have cb (i) : C i * B i = F i := by
    dsimp only [C,B,F]
    rw [product_later i (fun j => (j : ℝ)-i.val),←content_row_factorial d lam.val i.val i.isLt,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]
    congr 1
    · refine prod_congr rfl fun k _ => ?_
      simp only [content]
      push_cast [Nat.cast_sub i.isLt.le]
      ring
    · refine prod_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (mem_Ioo.mp hj).1.le]
  have ha (i) : H i * A i = F i := by
    dsimp only [H,A,F]
    rw [←hook_row_factorial d lam.val lam.property.2 i.val i.isLt,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]
    congr 1
    change (∏ j : Fin d, if i < j then (fun t : ℕ => (lam.val.rowLen i.val : ℝ)-lam.val.rowLen t+t-i.val) j.val else 1) = _
    rw [product_later i (fun t : ℕ => (lam.val.rowLen i.val : ℝ)-lam.val.rowLen t+t-i.val)]
    apply prod_congr rfl
    intro j hj
    obtain ⟨hij,hjd⟩ := mem_Ioo.mp hj
    have hrow := lam.val.rowLen_anti i.val j hij.le
    have hle : ellN d lam.val j ≤ ellN d lam.val i.val := by unfold ellN; omega
    rw [Nat.cast_sub hle]
    simp only [ellN,Nat.cast_add]
    have h1 : d-1-i.val+i.val+1=d := by omega
    have h2 : d-1-j+j+1=d := by omega
    have a1 : ((d-1-i.val : ℕ) : ℝ)+i.val+1=d := by exact_mod_cast h1
    have a2 : ((d-1-j : ℕ) : ℝ)+j+1=d := by exact_mod_cast h2
    linarith
  have rd (i) : R i * D i = F i := by
    change _ = ((rows lam i + (d-1-i.val)).factorial : ℝ)
    exact shifted_factorial _ _
  have hP : p1p2 lam = (∏ i, A i)^2 / ((∏ i, B i)*(∏ i, D i)) := by
    unfold p1p2
    apply congrArg (fun x : ℝ => x/((∏ i, B i)*(∏ i, D i)))
    rw [←Finset.prod_pow]
    refine prod_congr rfl fun i _ => ?_
    dsimp [A]
    rw [←Finset.prod_pow]
    refine prod_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h]
  obtain ⟨hV,hW⟩ := physical_hook_dimensions lam
  rw [prod_div_distrib,product_over_cells,product_over_cells] at hV
  rw [product_over_cells] at hW
  change (dimV lam : ℝ) = (∏ i, C i)/(∏ i,H i) at hV
  change (dimW lam : ℝ) = (n.factorial : ℝ)/(∏ i,H i) at hW
  rw [isotypic_dimension]
  rw [←Complex.ofReal_natCast (dimV lam),←Complex.ofReal_natCast (dimW lam),←Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [hV,hW,hP]
  apply quotient_identity (F := ∏ i, F i)
  · exact (prod_pos fun i _ => by dsimp [F]; positivity).ne'
  · rw [←prod_mul_distrib]; exact prod_congr rfl fun i _ => cb i
  · rw [←prod_mul_distrib]; exact prod_congr rfl fun i _ => ha i
  · rw [←prod_mul_distrib]; exact prod_congr rfl fun i _ => rd i

end InterchangePort

/- Multinomial entropy estimates from Google DeepMind Formal Papers, commit
94fff692b0dbcb180cc59e69209efff65358e7d3, Apache-2.0.
The original file is PaperLib/Combinatorics/Enumerative/Multinomial/StirlingEntropy.lean.
This excerpt uses the Prove2Me Mathlib pin and omits the unrelated probability estimates. -/

open scoped Nat
namespace PaperLib.Nat

private lemma multinomial_eq_one_of_sum_eq_zero {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    (hn : ∑ i ∈ s, a i = 0) : Nat.multinomial s a = 1 := by
  have ha0 : ∀ i ∈ s, a i = 0 := Finset.sum_eq_zero_iff.mp hn
  rw [Nat.multinomial, hn, Finset.prod_eq_one fun i hi ↦ by rw [ha0 i hi]; rfl]
  rfl

private lemma prod_div_pow_eq_exp_neg_sum {ι : Type*} {s : Finset ι} {a : ι → ℕ} {n : ℕ}
    (hn : ∑ i ∈ s, a i = n) :
    ∏ i ∈ s, ((a i : ℝ) / n) ^ a i =
      Real.exp (-∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rcases Nat.eq_zero_or_pos (a i) with hai | hai
  · simp [hai]
  · have hn_pos : 0 < n := by
      have hle : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      omega
    have hai_r : (0 : ℝ) < a i := Nat.cast_pos.mpr hai
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hpos : (0 : ℝ) < ((a i : ℝ) / n) ^ a i := pow_pos (div_pos hai_r hn_r) (a i)
    rw [← Real.exp_log hpos, Real.log_pow, Real.log_div hai_r.ne' hn_r.ne',
      Real.log_div hn_r.ne' hai_r.ne']
    congr 1; ring

private lemma factorial_mul_pow_le (p q : ℕ) : p ! * p ^ q ≤ q ! * p ^ p := by
  rcases le_or_gt p q with hpq | hpq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    clear hpq
    induction d with
    | zero => simp
    | succ d ih =>
      calc p ! * p ^ (p + (d + 1)) = (p ! * p ^ (p + d)) * p := by rw [← add_assoc, pow_succ]; ring
        _ ≤ ((p + d)! * p ^ p) * (p + d + 1) := Nat.mul_le_mul ih (by omega)
        _ = (p + (d + 1))! * p ^ p := by rw [← add_assoc, Nat.factorial_succ]; ring
  · suffices ∀ k ≤ p, p ! * p ^ (p - k) ≤ (p - k)! * p ^ p by
      simpa [Nat.sub_sub_self hpq.le] using this (p - q) (Nat.sub_le p q)
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : p - k = p - (k + 1) + 1 := by omega
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < p)
      calc (p ! * p ^ (p - (k + 1))) * p = p ! * p ^ (p - k) := by rw [hsub, pow_succ, mul_assoc]
        _ ≤ (p - k)! * p ^ p := ih (by omega)
        _ = (p - (k + 1) + 1) * ((p - (k + 1))! * p ^ p) := by rw [hsub, Nat.factorial_succ]; ring
        _ ≤ p * ((p - (k + 1))! * p ^ p) := Nat.mul_le_mul_right _ (by omega)
        _ = ((p - (k + 1))! * p ^ p) * p := mul_comm _ _

private lemma multinomial_mul_prod_pow_le {ι : Type*} {s : Finset ι} {a b : ι → ℕ} {n : ℕ}
    (ha : ∑ i ∈ s, a i = n) (hb : ∑ i ∈ s, b i = n) :
    Nat.multinomial s b * ∏ i ∈ s, a i ^ b i ≤ Nat.multinomial s a * ∏ i ∈ s, a i ^ a i := by
  set D : ℕ := (∏ i ∈ s, (a i)!) * ∏ i ∈ s, (b i)!
  have hD_pos : 0 < D := Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hD_pos
  calc (Nat.multinomial s b * ∏ i ∈ s, a i ^ b i) * D
      = ((∏ i ∈ s, (b i)!) * Nat.multinomial s b) * ∏ i ∈ s, ((a i)! * a i ^ b i) := by
          dsimp only [D]; rw [Finset.prod_mul_distrib]; ring
    _ = n ! * ∏ i ∈ s, ((a i)! * a i ^ b i) := by rw [Nat.multinomial_spec, hb]
    _ ≤ n ! * ∏ i ∈ s, ((b i)! * a i ^ a i) :=
          Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ factorial_mul_pow_le (a i) (b i)))
    _ = ((∏ i ∈ s, (a i)!) * Nat.multinomial s a) * ∏ i ∈ s, ((b i)! * a i ^ a i) := by
          rw [Nat.multinomial_spec, ha]
    _ = (Nat.multinomial s a * ∏ i ∈ s, a i ^ a i) * D := by
          dsimp only [D]; rw [Finset.prod_mul_distrib]; ring

private lemma card_piAntidiag_le_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    (Finset.piAntidiag s n).card ≤ (n + 1) ^ s.card := by
  let T : Finset (s → ℕ) := Fintype.piFinset fun _ : s ↦ Finset.range (n + 1)
  rw [← show T.card = (n + 1) ^ s.card by simp [T, Fintype.card_piFinset]]
  refine Finset.card_le_card_of_injOn (fun (b : ι → ℕ) (i : s) ↦ b i.1) (fun b hb ↦ ?_) ?_
  · obtain ⟨hsum, -⟩ := Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb)
    exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) i.2).trans_eq hsum)))
  · intro b₁ hb₁ b₂ hb₂ heq
    have h₁ := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb₁)).2
    have h₂ := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb₂)).2
    funext j
    by_cases hj : j ∈ s
    · exact congrFun heq ⟨j, hj⟩
    · rw [show b₁ j = 0 by by_contra hne; exact hj (h₁ j hne),
        show b₂ j = 0 by by_contra hne; exact hj (h₂ j hne)]

/-- **Empirical multinomial probability bound**: for any finite set `s : Finset ι` and multiplicity
map `a : ι → ℕ` summing to `n` on `s`, the empirical-frequency multinomial term satisfies
`(Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i ≤ 1`. -/
theorem choose_multinomial_mul_pow_div_le_one {ι : Type*} {s : Finset ι} {a : ι → ℕ} {n : ℕ}
    (hn : ∑ i ∈ s, a i = n) :
    (Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [multinomial_eq_one_of_sum_eq_zero hn,
      Finset.prod_eq_one fun i hi ↦ by simp [Finset.sum_eq_zero_iff.mp hn i hi]]
    norm_num
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    let a' : ι → ℕ := fun i ↦ if i ∈ s then a i else 0
    have ha'_mem : a' ∈ Finset.piAntidiag s n := by
      refine Finset.mem_piAntidiag.mpr ⟨?_, fun i hi ↦ by by_contra hni; simp [a', hni] at hi⟩
      rw [← hn]; exact Finset.sum_congr rfl fun i hi ↦ by simp only [a', hi, ↓reduceIte]
    have hmult : Nat.multinomial s a = Nat.multinomial s a' :=
      Nat.multinomial_congr fun i hi ↦ by simp only [a', hi, ↓reduceIte]
    have hprod : ∏ i ∈ s, ((a i : ℝ) / n) ^ a i = ∏ i ∈ s, ((a i : ℝ) / n) ^ a' i :=
      Finset.prod_congr rfl fun i hi ↦ by simp only [a', hi, ↓reduceIte]
    calc (Nat.multinomial s a : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a i
        = (Nat.multinomial s a' : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ a' i := by rw [hmult, hprod]
      _ ≤ ∑ k ∈ Finset.piAntidiag s n,
            (Nat.multinomial s k : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ k i :=
          Finset.single_le_sum
            (f := fun k : ι → ℕ ↦ (Nat.multinomial s k : ℝ) * ∏ i ∈ s, ((a i : ℝ) / n) ^ k i)
            (fun k _ ↦ by positivity) ha'_mem
      _ = (∑ i ∈ s, (a i : ℝ) / n) ^ n := by
          simpa using (Finset.sum_pow_eq_sum_piAntidiag s (fun i ↦ (a i : ℝ) / n) n).symm
      _ = 1 := by rw [← Finset.sum_div, ← Nat.cast_sum, hn, div_self hn_ne, one_pow]

/-- **Csiszár–Shields exponential upper bound on multinomial coefficients**: for any `s : Finset ι`
and `a : ι → ℕ` with `∑ i ∈ s, a i = n`,
`(Nat.multinomial s a : ℝ) ≤ exp (∑ i ∈ s, a i * log (n / a i))`, where summands with `a i = 0`
vanish via `0 * log _ = 0`. -/
theorem choose_multinomial_le_exp {ι : Type*} {s : Finset ι} {a : ι → ℕ} {n : ℕ}
    (hn : ∑ i ∈ s, a i = n) :
    (Nat.multinomial s a : ℝ) ≤ Real.exp (∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)) := by
  set S : ℝ := ∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)
  have h1 := choose_multinomial_mul_pow_div_le_one hn
  rw [prod_div_pow_eq_exp_neg_sum hn] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos S).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h2

/-- **Csiszár–Shields polynomial-loss lower bound on multinomial coefficients**: for any
`s : Finset ι` and `a : ι → ℕ` with `∑ i ∈ s, a i = n`,
`exp (∑ i ∈ s, a i * log (n / a i)) ≤ (n + 1) ^ s.card * Nat.multinomial s a`. -/
theorem exp_le_mul_choose_multinomial {ι : Type*} {s : Finset ι} {a : ι → ℕ} {n : ℕ}
    (hn : ∑ i ∈ s, a i = n) :
    Real.exp (∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)) ≤
      ((n + 1 : ℝ) ^ s.card) * (Nat.multinomial s a : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [multinomial_eq_one_of_sum_eq_zero hn,
      Finset.sum_eq_zero fun i hi ↦ by simp [Finset.sum_eq_zero_iff.mp hn i hi]]
    simp
  · have hnat : n ^ n ≤ (n + 1) ^ s.card * (Nat.multinomial s a * ∏ i ∈ s, a i ^ a i) :=
      calc n ^ n = (∑ i ∈ s, a i) ^ n := by rw [hn]
        _ = ∑ b ∈ Finset.piAntidiag s n, Nat.multinomial s b * ∏ i ∈ s, a i ^ b i :=
              Finset.sum_pow_eq_sum_piAntidiag s a n
        _ ≤ ∑ _b ∈ Finset.piAntidiag s n, (Nat.multinomial s a * ∏ i ∈ s, a i ^ a i) :=
              Finset.sum_le_sum fun b hb ↦
                multinomial_mul_prod_pow_le hn (Finset.mem_piAntidiag.mp hb).1
        _ ≤ (n + 1) ^ s.card * (Nat.multinomial s a * ∏ i ∈ s, a i ^ a i) := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (card_piAntidiag_le_pow s n)
    have hcast : (n : ℝ) ^ n ≤
        ((n + 1 : ℝ) ^ s.card) * (Nat.multinomial s a : ℝ) * ∏ i ∈ s, (a i : ℝ) ^ a i := by
      have h : ((n ^ n : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hnat
      push_cast at h; linarith
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn_pos) n
    have hprod_div : (∏ i ∈ s, (a i : ℝ) ^ a i) / (n : ℝ) ^ n =
        ∏ i ∈ s, ((a i : ℝ) / n) ^ a i := by
      rw [show (n : ℝ) ^ n = ∏ i ∈ s, (n : ℝ) ^ a i by rw [Finset.prod_pow_eq_pow_sum, hn],
        ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (div_pow (a i : ℝ) (n : ℝ) (a i)).symm
    have hone : 1 ≤ ((n + 1 : ℝ) ^ s.card) * (Nat.multinomial s a : ℝ) *
        ∏ i ∈ s, ((a i : ℝ) / n) ^ a i := by
      have hdiv := (div_le_div_iff_of_pos_right hn_pow_pos).mpr hcast
      rwa [div_self hn_pow_pos.ne', mul_div_assoc, hprod_div] at hdiv
    set S : ℝ := ∑ i ∈ s, (a i : ℝ) * Real.log ((n : ℝ) / a i)
    rw [prod_div_pow_eq_exp_neg_sum hn] at hone
    have hexp := mul_le_mul_of_nonneg_right hone (Real.exp_pos S).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hexp

end PaperLib.Nat

open MFInterchange Finset
namespace InterchangePort

/-- Count all boxes by their row fibers. -/
theorem sum_young_rows {d n : ℕ} (lam : Omega d n) : ∑ i, rows lam i = n := by
  have h : lam.val.card = ∑ i ∈ range d, lam.val.rowLen i := by
    simp_rw [YoungDiagram.rowLen_eq_card]
    apply Finset.card_eq_sum_card_fiberwise
    exact fun c hc => mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le
      ((lam.val.colLen_anti 0 c.2 c.2.zero_le).trans lam.property.2))
  rw [← Fin.sum_univ_eq_sum_range lam.val.rowLen] at h
  exact h.symm.trans lam.property.1

private theorem profile_entropy {d n : ℕ} (hn : 0 < n) (lam : Omega d n) :
    (n : ℝ) * entropy (xOf lam) =
      ∑ i, (rows lam i : ℝ) * Real.log ((n : ℝ) / rows lam i) := by
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [entropy,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases h : rows lam i = 0
  · simp [xOf,h,Real.negMulLog]
  · have h' : (rows lam i : ℝ) ≠ 0 := by exact_mod_cast h
    rw [xOf,Real.negMulLog,Real.log_div h' nn,Real.log_div nn h']
    field_simp
    ring

/-- The entropy sandwich for the multinomial term of C.1, with the mission's
normalization and the full power (n+1)^d including zero rows. -/
theorem young_multinomial_entropy {d n : ℕ} (hn : 0 < n) (lam : Omega d n) :
    Real.exp (n * entropy (xOf lam)) / ((n : ℝ)+1)^d ≤
      (n.factorial : ℝ) / ∏ i, ((rows lam i).factorial : ℝ) ∧
    (n.factorial : ℝ) / (∏ i, ((rows lam i).factorial : ℝ)) ≤
      Real.exp (n * entropy (xOf lam)) := by
  have h := sum_young_rows lam
  have hu := PaperLib.Nat.choose_multinomial_le_exp h
  have hl := PaperLib.Nat.exp_le_mul_choose_multinomial h
  have hp : 0 < ∏ i, ((rows lam i).factorial : ℝ) := Finset.prod_pos fun _ _ => by positivity
  have hm : (Nat.multinomial Finset.univ (rows lam) : ℝ) =
      (n.factorial : ℝ) / ∏ i, ((rows lam i).factorial : ℝ) := by
    apply (eq_div_iff hp.ne').2
    have e := Nat.multinomial_spec Finset.univ (rows lam)
    rw [h,mul_comm] at e
    exact_mod_cast e
  rw [←hm,profile_entropy hn lam]
  refine ⟨(div_le_iff₀ (by positivity)).2 ?_,hu⟩
  simpa [mul_comm] using hl

end InterchangePort

open MFInterchange Finset
namespace InterchangePort

private theorem shifted_row_product {M : Type*} [CommMonoid M] {d : ℕ} (i : Fin d) (f : ℕ → M) :
    (∏ j : Fin d, if i < j then f (j.val-i.val) else 1) =
      ∏ r ∈ Icc 1 (d-1-i.val), f r := by
  rw [←Finset.prod_filter]
  apply Finset.prod_bij (fun j _ => j.val - i.val)
  · intro j hj
    have hs := (mem_filter.mp hj).2
    have hi : i.val < j.val := hs
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro j hj k hk he
    have hj' : i.val < j.val := (mem_filter.mp hj).2
    have hk' : i.val < k.val := (mem_filter.mp hk).2
    apply Fin.ext
    omega
  · intro r hr
    obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
    let j : Fin d := ⟨i.val+r,by omega⟩
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,show i.val < i.val+r by omega⟩,show i.val+r-i.val = r by omega⟩
  · intro _ _
    rfl

private theorem pair_constant (x : ℝ) (d : ℕ) :
    (∏ i : Fin d, ∏ j : Fin d, if i < j then x else 1) = x ^ (d.choose 2) := by
  have hr (i : Fin d) : (∏ j : Fin d, if i < j then x else 1) = x ^ i.rev.val := by
    rw [shifted_row_product i (fun _ => x),prod_const,Nat.card_Icc]
    congr 1
    change _ = d-(i.val+1)
    omega
  simp_rw [hr]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  calc
    ∑ i : Fin d, i.rev.val = ∑ i : Fin d, i.val := Equiv.sum_comp (Fin.revPerm : Fin d ≃ Fin d) _
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id,Nat.choose_two_right]

private noncomputable def rowFactor {d n : ℕ} (lam : Omega d n) (i j : Fin d) : ℝ :=
  if i < j then
    ((rows lam i : ℝ) - rows lam j + (j.val : ℝ) - i.val)^2 /
      (((j.val : ℝ)-i.val) * (rows lam i + ((j.val : ℝ)-i.val))) else 1

private theorem factorization {d n : ℕ} (lam : Omega d n) :
    p1p2 lam = ∏ i, ∏ j, rowFactor lam i j := by
  let A (i j : Fin d) : ℝ := if i < j then ((rows lam i : ℝ)-rows lam j+j.val-i.val)^2 else 1
  let B (i j : Fin d) : ℝ := if i < j then (j.val : ℝ)-i.val else 1
  let C (i j : Fin d) : ℝ := if i < j then (rows lam i : ℝ)+((j.val : ℝ)-i.val) else 1
  have hc (i : Fin d) : ∏ j, C i j = ∏ r ∈ Icc 1 (d-1-i.val), ((rows lam i : ℝ)+r) := by
    rw [←shifted_row_product i (fun r => (rows lam i : ℝ)+r)]
    refine prod_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [C,h,Nat.cast_sub (show i.val ≤ j.val from h.le)]
    · simp [C,h]
  change (∏ i, ∏ j, A i j) / ((∏ i, ∏ j, B i j) * _) = _
  simp_rw [←hc]
  rw [←prod_mul_distrib,←prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [←prod_mul_distrib,←prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [A,B,C,rowFactor,h]

/-- Each pair correction lies between 1/(n+d) and n+d. Row lengths decrease
down the diagram and each is bounded by the total number of boxes. -/
private theorem rowFactor_bounds {d n : ℕ} (lam : Omega d n) {i j : Fin d} (h : i < j) :
    1 / ((n : ℝ)+d) ≤ rowFactor lam i j ∧ rowFactor lam i j ≤ n + (d : ℝ) := by
  let a : ℝ := (rows lam i : ℝ)-rows lam j+j.val-i.val
  let b : ℝ := (j.val : ℝ)-i.val
  let c : ℝ := rows lam i+b
  let N : ℝ := n+d
  have hdiff : rows lam j ≤ rows lam i := lam.val.rowLen_anti _ _ h.le
  have hri : rows lam i ≤ n := calc
    _ = (lam.val.row i.val).card := lam.val.rowLen_eq_card
    _ ≤ lam.val.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := lam.property.1
  have hb : 1 ≤ b := by
    have h' : i.val+1 ≤ j.val := h
    have := (show (i.val : ℝ)+1 ≤ j.val by exact_mod_cast h')
    dsimp [b]; linarith
  have hba : b ≤ a := by
    have := (show (rows lam j : ℝ) ≤ rows lam i by exact_mod_cast hdiff)
    dsimp [b,a]; linarith
  have hac : a ≤ c := by dsimp [a,b,c]; linarith [Nat.cast_nonneg (α := ℝ) (rows lam j)]
  have hcN : c ≤ N := by
    have hi := (show (rows lam i : ℝ) ≤ n by exact_mod_cast hri)
    have hj := (show (j.val : ℝ) ≤ d by exact_mod_cast j.isLt.le)
    dsimp [c,N,b]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hp : 0 < b*c := mul_pos (by linarith) (by linarith)
  rw [rowFactor,if_pos h]
  change 1 / N ≤ a^2 / (b*c) ∧ a^2 / (b*c) ≤ N
  constructor
  · apply (div_le_div_iff₀ (by linarith : 0 < N) hp).2
    calc 1*(b*c) ≤ a*c := by nlinarith [mul_le_mul_of_nonneg_right hba (show 0≤c by linarith)]
         _ ≤ a*N := mul_le_mul_of_nonneg_left hcN (by linarith)
         _ ≤ a^2*N := by gcongr; nlinarith [mul_nonneg (show 0≤a by linarith) (show 0≤a-1 by linarith)]
  · apply (div_le_iff₀ hp).2
    calc a^2 = a*a := sq a
         _ ≤ N*c := mul_le_mul (hac.trans hcN) hac (by linarith) (by linarith)
         _ ≤ N*(b*c) := by gcongr; nlinarith [mul_nonneg (show 0≤b-1 by linarith) (show 0≤c by linarith)]

/-- The pair correction in the Young dimension formula incurs at most one
factor n+d in either direction per unordered pair of rows. -/
theorem young_dimension_factor_bounds {d n : ℕ} (hn : 0 < n) (lam : Omega d n) :
    1 / ((n : ℝ)+d)^(d.choose 2) ≤ p1p2 lam ∧ p1p2 lam ≤ ((n : ℝ)+d)^(d.choose 2) := by
  let N : ℝ := n+d
  have hN : 0 < N := by dsimp [N]; positivity
  have hr (i j : Fin d) : (if i < j then 1/N else 1) ≤ rowFactor lam i j ∧
      rowFactor lam i j ≤ (if i < j then N else 1) := by
    by_cases h : i < j
    · simpa [h,N] using rowFactor_bounds lam h
    · simp [h,rowFactor]
  have hpos (i j : Fin d) : 0 ≤ (if i < j then 1/N else 1) := by
    split_ifs <;> positivity
  rw [factorization,←_root_.one_div_pow,←pair_constant,←pair_constant]
  constructor
  · exact prod_le_prod (fun i _ => prod_nonneg fun j _ => hpos i j)
      (fun i _ => prod_le_prod (fun j _ => hpos i j) (fun j _ => (hr i j).1))
  · exact prod_le_prod (fun i _ => prod_nonneg fun j _ => (hpos i j).trans (hr i j).1)
      (fun i _ => prod_le_prod (fun j _ => (hpos i j).trans (hr i j).1) (fun j _ => (hr i j).2))

end InterchangePort

open MFInterchange
namespace InterchangePort
/-- Both entropy inequalities of C.1 follow from its exact dimension formula.
The constants here agree with the displayed inequalities, also at boundary
shapes with zero row coordinates. -/
theorem trace_entropy_of_formula {d n : ℕ} (hn : 0 < n) (lam : Omega d n)
    (h : Matrix.trace (Pi lam) =
      ((((n.factorial : ℝ) / ∏ i : Fin d, ((rows lam i).factorial : ℝ)) * p1p2 lam : ℝ) : ℂ)) :
    Real.exp (n * entropy (xOf lam)) / (((n : ℝ) + 1) ^ d * ((n : ℝ) + d) ^ (d.choose 2)) ≤
      (Matrix.trace (Pi lam)).re ∧
    (Matrix.trace (Pi lam)).re ≤ ((n : ℝ) + d) ^ (d.choose 2) * Real.exp (n * entropy (xOf lam)) := by
  obtain ⟨hm₁,hm₂⟩ := young_multinomial_entropy hn lam
  obtain ⟨hp₁,hp₂⟩ := young_dimension_factor_bounds hn lam
  rw [h,Complex.ofReal_re]
  constructor
  · calc _ = (Real.exp (n * entropy (xOf lam)) / (((n : ℝ)+1)^d)) *
                 (1 / (((n : ℝ)+d)^(d.choose 2))) := by ring
         _ ≤ _ := mul_le_mul hm₁ hp₁ (by positivity) (by positivity)
  · rw [mul_comm (((n : ℝ)+d)^_)]
    exact mul_le_mul hm₂ hp₂ (le_trans (by positivity) hp₁) (by positivity)

end InterchangePort

open MFInterchange InterchangePort

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (lam : Omega d n) :
    Matrix.trace (Pi lam) =
      ((((n.factorial : ℝ) / ∏ i : Fin d, ((rows lam i).factorial : ℝ)) * p1p2 lam : ℝ) : ℂ) ∧
    Real.exp (n * entropy (xOf lam)) / (((n : ℝ) + 1) ^ d * ((n : ℝ) + d) ^ (d.choose 2)) ≤
      (Matrix.trace (Pi lam)).re ∧
    (Matrix.trace (Pi lam)).re ≤ ((n : ℝ) + d) ^ (d.choose 2) * Real.exp (n * entropy (xOf lam)) := by
  have h := exact_young_dimension lam
  exact ⟨h,trace_entropy_of_formula (by omega) lam h⟩
