-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.R_splitCentre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:38:15.889508+00:00
-- url     : https://prove2.me/submissions/e6fde7c7-2e82-468b-8c8a-23e5f026a919

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Theorems.hex_18.hex_cf.Thm_GlobalTheory_CuspRep_CuspidalL2GL_L2cusp_le
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_a5.hex_07.Thm_GlobalTheory_AutomorphicL2Unitary_MemL2Quotient_toL2_eq_iff_ae_eq
import Theorems.hex_43.hex_24.Thm_GlobalTheory_AutomorphicL2Unitary_right_translate_toL2
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a))
variable {μ} {φ : GA E a → ℂ} {V : Submodule ℂ (Sm E a)} {F : L2 (latticeGL E a) μ}
variable [μ.IsHaarMeasure]
variable [μ.IsMulRightInvariant]
namespace GlobalTheory.CuspRep.CuspidalL2GL
theorem _root_.solution (t : ℝ) (hF : F ∈ L2cusp μ) : R (latticeGL E a) μ (splitCentre E a t) F = F := by
  have := L2cusp_le (μ := μ) (ContinuousLinearMap.isClosed_ker (R (latticeGL E a) μ (splitCentre E a t) - 1))
    (fun φ hφ h => by
      refine sub_eq_zero.2 ((right_translate_toL2 h _).trans ?_)
      exact ((h.mul_right _).toL2_eq_iff_ae_eq h).2 (.of_forall fun g => by
        beta_reduce; rw [← splitCentre_comm, hφ.2.2.1])) hF
  exact sub_eq_zero.1 this
end GlobalTheory.CuspRep.CuspidalL2GL
