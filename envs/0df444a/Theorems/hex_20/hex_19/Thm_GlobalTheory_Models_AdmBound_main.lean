-- Prove2me | Theorems.hex_20.hex_19.Thm_GlobalTheory_Models_AdmBound_main
-- name    : GlobalTheory.Models.AdmBound.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:52:29.703845+00:00
-- url     : https://prove2.me/theorems/2019f4c2-0116-50f5-985f-8bcfce0bcc4e
-- title:
--   Adm Bound: main
-- statement:
--   The Adm Bound construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleCocyclesCardLeSumDims.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleCocyclesCardLeSumDims.lean#L73-L81

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_09.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPhiGammaModelExtensionCocyclePairStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_ed.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelSenWeightCountStatement
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModelStatement
import Definitions.hex_f7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAddStatement
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCoboundariesOfHerrPairCoboundaryStatement
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesIndependentModCoboundariesLeStatement
import Definitions.hex_f6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapAevalNab
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleCocyclesCardLeSumDims
import Theorems.hex_33.hex_3c.Thm_GlobalTheory_AbelianStatement_main
import Theorems.hex_57.hex_8d.Thm_GlobalTheory_LatticeComap_main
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
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.AdmBound

theorem GlobalTheory.Models.AdmBound.main : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.LemmaPsi → ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι → Dt.T1 l → Dt.T2 l → Dt.T3 l → ∀ (s : ℕ) (z : Fin s → G → Fin M.T.m → k), (∀ a, z a ∈ M.twistedModelAdmissibleCocycles M.T) → LinearIndependent k (fun a => (cob M.T).mkQ (z a)) → s ≤ Dt.dsum := by sorry
