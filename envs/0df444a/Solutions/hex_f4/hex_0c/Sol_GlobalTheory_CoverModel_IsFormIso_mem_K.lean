-- Prove2me | solution 1 for GlobalTheory.CoverModel.IsFormIso.mem_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:11:47.43384+00:00
-- url     : https://prove2.me/submissions/cd8f0838-fc19-4b84-bbd3-6a69908767aa

import Mathlib
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_3c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesHarishChandra
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Theorems.hex_a5.hex_84.Thm_GlobalTheory_CoverModel_IsFormIso_mem_UJ
import Theorems.hex_03.hex_27.Thm_GlobalTheory_CoverModel_mem_K_iff
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b2.hex_1d.Thm_Formalism_HC_HostRaw_mem_K_iff
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_d2.hex_a5.Thm_GlobalTheory_FockCompare_CartanRel_isKC_iff
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_RealPar_BlockOrd_cov_mem
import Theorems.hex_51.hex_9c.Thm_GlobalTheory_RealPar_KStabLie_isKC_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Matrix MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters GlobalTheory.RealPar GlobalTheory.ConjDS GlobalTheory.CoverDS GlobalTheory.Chain.RealIt.LocalFromCover
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoverModel
variable {p q n : ℕ}
variable {ε : Fin n → Bool} {φ : Mat p q → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CoverModel
namespace IsFormIso
theorem _root_.solution (h : IsFormIso ε φ) (T : GrpData p q) (x : T.G) :
    φ ((T.cov x : GL (Ix p q) ℂ) : Mat p q) ∈ Formalism.REAL.Kset ε ↔ x ∈ T.Kset := by
  rw [mem_K_iff, ← h.form, ← h.mul, ← h.mul, h.bij.1.eq_iff, ← KStabLie.isKC_iff]
  exact and_iff_right ((h.mem_UJ _).2 (T.cov_mem x))
end IsFormIso
end GlobalTheory.CoverModel
