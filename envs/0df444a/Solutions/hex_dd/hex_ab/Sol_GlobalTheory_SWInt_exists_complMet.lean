-- Prove2me | solution 1 for GlobalTheory.SWInt.exists_complMet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:30:56.096482+00:00
-- url     : https://prove2.me/submissions/955fd77a-60b5-44f2-8303-e43428516b43

import Mathlib
import Definitions.hex_7f.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetNeZeroOfIsWittBasis
import Definitions.hex_dd.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsField
import Definitions.hex_3f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthogonalSumAndHyperbolicSumSpaces
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsComplSpace
import Theorems.hex_e5.hex_a6.Thm_GlobalTheory_SWInt_complMet_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_26.hex_d7.Thm_Formalism_FourierDecayAlt_Q_TInvW_coord
import Theorems.hex_ae.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_coord
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord
import Theorems.hex_0f.hex_f1.Thm_GlobalTheory_AnisoStdModel_ranks
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_DatumLaw_ranks
import Theorems.hex_a9.hex_3d.Thm_GlobalTheory_Mem_nonempty_record
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit GlobalTheory.SWLink
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWInt
namespace GlobalTheory.SWInt
theorem _root_.solution : ∃ (F E : Type) (_ : Field F) (_ : NumberField F) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (σ : E →ₐ[F] E), ∀ m t, ComplMet σ m t False := by
  obtain ⟨D⟩ := GlobalTheory.Mem.nonempty_record
  refine ⟨D.host.F, D.host.E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, D.sp.cm.sig,
    fun m t => ?_⟩
  obtain ⟨-, V, -, rfl, h⟩ := GlobalTheory.AnisoStdModel.ranks D 0 m
  exact complMet_of D V h t
end GlobalTheory.SWInt
