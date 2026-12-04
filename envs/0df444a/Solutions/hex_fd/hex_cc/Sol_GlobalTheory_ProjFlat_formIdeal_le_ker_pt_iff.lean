-- Prove2me | solution 1 for GlobalTheory.ProjFlat.formIdeal_le_ker_pt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:54.806572+00:00
-- url     : https://prove2.me/submissions/7165910e-275a-4bd6-9f06-bd86eb8a90ee

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
import Theorems.hex_ab.hex_c3.Thm_GlobalTheory_ProjFlat_appLE_pt_aeval
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_d3.hex_b2.Thm_GlobalTheory_ProjQuot_aeval_mem_formIdeal_iff
import Theorems.hex_10.hex_9d.Thm_GlobalTheory_ProjQuot_ideal_secIdeal_formSec
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjFlat
theorem _root_.solution (J : Ideal (MvPolynomial (Fin (n + 1)) R)) (c : R →+* A) (v : Fin (n + 1) → A)
    (hv : Ideal.span (Set.range v) = ⊤) :
    formIdeal J ≤ (pt c v hv).ker ↔ ∀ t G, G.IsHomogeneous t → G ∈ J → eval₂ c v G = 0 := by
  constructor
  · intro h t G hG jG
    refine eq_zero_of_fnOn_eq_zero hv fun i => ?_
    have h1 := (pt c v hv).ideal_ker_le _
      (h _ ((aeval_mem_formIdeal_iff J i hG).2 ⟨0, by rwa [pow_zero, _root_.one_mul]⟩))
    rw [← appLE_pt_aeval c v hv i (pt_preimage_chart c v hv i).ge hG]
    have h2 : ((pt c v hv).appLE _ _ (pt_preimage_chart c v hv i).ge).hom (aeval (ratio R n i) G) = 0 :=
      (congrArg (resG _ (pt_preimage_chart c v hv i).ge) h1).trans (map_zero _)
    rw [h2, zero_mul]
  · intro h
    have := isProper_str R n
    have : QuasiCompact (pt c v hv ≫ PSpace.str R n) := inferInstance
    have : QuasiCompact (pt c v hv) := QuasiCompact.of_comp _ (PSpace.str R n)
    refine iSup_le fun p => Scheme.IdealSheafData.le_of_iSup_eq_top
      (fun i => ⟨chart R n i, isAffineOpen_chart R n i⟩) (iSup_chart R n) fun i => ?_
    rw [ideal_secIdeal_formSec, Ideal.span_singleton_le_iff_mem, Scheme.Hom.ker_apply, RingHom.mem_ker,
      Scheme.Hom.app_eq_appLE]
    have e := appLE_pt_aeval c v hv i le_rfl p.2.1
    rw [h _ _ p.2.1 p.2.2, map_zero] at e
    have hu : IsUnit (fnOn (pt c v hv ⁻¹ᵁ chart R n i) (v i)) := isUnit_of_basicOpen_eq _ (by
      rw [basicOpen_fnOn, pt_preimage_chart, inf_idem])
    exact (hu.pow _).mul_left_eq_zero.1 e
end GlobalTheory.ProjFlat
