-- Prove2me | solution 1 for GlobalTheory.SplitCells.mem_range_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:19.296428+00:00
-- url     : https://prove2.me/submissions/8b2b616b-9bc4-4070-bb62-34033ffaedad

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
import Theorems.hex_48.hex_18.Thm_GlobalTheory_SplitCells_mulVec_inv
import Theorems.hex_1b.hex_4e.Thm_GlobalTheory_SplitCells_exists_pt
import Theorems.hex_00.hex_8e.Thm_GlobalTheory_SplitCells_pt_mem
import Theorems.hex_7e.hex_ea.Thm_GlobalTheory_SplitCells_pt_mem_field
import Theorems.hex_b9.hex_9a.Thm_GlobalTheory_SplitCells_fix_of_not_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.SplitCells
variable {R : Type} [CommRing R] {N r : ℕ}
variable {Q : Matrix (Fin (N + 1)) (Fin (r + 1)) R} {Q' : Matrix (Fin (r + 1)) (Fin (N + 1)) R} (h : Q' * Q = 1)
include h
namespace GlobalTheory.SplitCells
theorem _root_.solution (c : Fin (r + 1)) (hv) (x : PSpace R N) :
    x ∈ Set.range (pt (C : R →+* MvPolynomial (Fin r) R) ((Q.map C).mulVec (tv R c)) hv) ↔
      (∀ k, x ∉ Proj.basicOpen (grading R N) (lin (res Q Q' k))) ∧
        x ∈ Proj.basicOpen (grading R N) (lin (Q' c)) := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun k => ?_, ?_⟩
    · rw [pt_mem, not_not, Matrix.mulVec_mulVec, ← Matrix.map_mul, res, Matrix.sub_mul, Matrix.mul_assoc, h,
        Matrix.one_mul, Matrix.mul_one, sub_self, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
      exact zero_mem _
    · rw [pt_mem, mulVec_inv _ h, tv, Fin.insertNth_apply_same]
      exact fun h1 => y.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · rintro ⟨h1, h2⟩
    obtain ⟨K, _, b, w, hw, y, rfl⟩ := exists_pt x
    have h3 := fix_of_not_mem b w hw y h1
    rw [pt_mem_field] at h2
    set u := (Q'.map b).mulVec w
    let ψ : MvPolynomial (Fin r) R →+* K := eval₂Hom b fun k => (u c)⁻¹ * u (c.succAbove k)
    have hb : ψ.comp C = b := RingHom.ext fun a => eval₂Hom_C _ _ a
    have h4 : ψ ∘ tv R c = (u c)⁻¹ • u := by
      funext k
      refine Fin.succAboveCases c ?_ (fun k => ?_) k
      · simp [h2]
      · simp [ψ]
    have h5 : ψ ∘ (Q.map C).mulVec (tv R c) = (u c)⁻¹ • w := by
      funext k
      rw [Function.comp_apply, RingHom.map_mulVec, Matrix.map_map, ← RingHom.coe_comp, hb, h4,
        Matrix.mulVec_smul, h3]
    refine ⟨spMap ψ y, ?_⟩
    rw [← Scheme.Hom.comp_apply, spMap_pt]
    have h6 : ∀ (b' : R →+* K) (w' : Fin (N + 1) → K) (hw' : _), b' = b → w' = (u c)⁻¹ • w →
        pt b' w' hw' = pt b w hw := by
      rintro _ w' hw' rfl e
      exact ((pt_eq_pt_iff _ hw hw').2 ⟨(Units.mk0 _ h2)⁻¹, e⟩).symm
    rw [h6 _ _ _ hb h5]
end GlobalTheory.SplitCells
