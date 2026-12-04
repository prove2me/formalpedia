-- Prove2me | solution 1 for GlobalTheory.T.admissible_cocycles_card_le_sum_dims
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:41:35.60566+00:00
-- url     : https://prove2.me/submissions/02da5d85-5b70-4bf0-b0e9-da34754243b7

import Mathlib
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleCocyclesCardLeSumDims
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleCocyclesCardLeSumDimsStatement
import Theorems.hex_33.hex_3c.Thm_GlobalTheory_AbelianStatement_main
import Theorems.hex_57.hex_8d.Thm_GlobalTheory_LatticeComap_main
import Theorems.hex_20.hex_19.Thm_GlobalTheory_Models_AdmBound_main
import Theorems.hex_bb.hex_ea.Thm_GlobalTheory_Models_PolarBound_main
import Theorems.hex_e6.hex_2a.Thm_GlobalTheory_PhiGam_CloseTw_main
import Theorems.hex_5d.hex_f8.Thm_GlobalTheory_PhiGam_Close_main
import Theorems.hex_11.hex_b2.Thm_GlobalTheory_PhiGam_Gauge_main
import Theorems.hex_aa.hex_45.Thm_GlobalTheory_PhiGam_GmultAdd_main
import Theorems.hex_a6.hex_24.Thm_GlobalTheory_PhiGam_PolarCount_main
import Theorems.hex_7c.hex_47.Thm_GlobalTheory_PhiGam_PolarKernel_main
import Theorems.hex_77.hex_0a.Thm_GlobalTheory_PhiGam_QuotShift_main
import Theorems.hex_82.hex_b1.Thm_GlobalTheory_PhiGam_Sat_main
import Theorems.hex_fa.hex_48.Thm_GlobalTheory_PhiGam_SenAdd_main
import Theorems.hex_b4.hex_dc.Thm_GlobalTheory_PowerMembershipInertiaEigenvalues_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.LemmaPsi → ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι → Dt.T1 l → Dt.T2 l → Dt.T3 l → ∀ (s : ℕ) (z : Fin s → G → Fin M.T.m → k), (∀ a, z a ∈ M.twistedModelAdmissibleCocycles M.T) → LinearIndependent k (fun a => (cob M.T).mkQ (z a)) → s ≤ Dt.dsum := by
  first | exact @GlobalTheory.Models.AdmBound.main | exact GlobalTheory.Models.AdmBound.main | (intros; apply GlobalTheory.Models.AdmBound.main <;> assumption)
end _root_.GlobalTheory.T
