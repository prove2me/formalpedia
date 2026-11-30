-- Prove2me | Theorems.hex_41.hex_64.Thm_GlobalTheory_Models_AdmBound_indep_pairs
-- name    : GlobalTheory.Models.AdmBound.indep_pairs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:52:02.470457+00:00
-- url     : https://prove2.me/theorems/416460f3-518f-5089-98a8-f3d955c966e1
-- title:
--   Adm Bound: indep pairs
-- statement:
--   The Adm Bound construction uses the indep pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleCocyclesCardLeSumDims.lean#L39-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleCocyclesCardLeSumDims.lean#L39-L58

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

theorem GlobalTheory.Models.AdmBound.indep_pairs {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n]
    {R : RingPG k l} (F : DFun R n G) (A : Ob k G) {s : ℕ} (z : Fin s → G → Fin A.m → k)
    (b g : Fin s → ZMod n → Vc k A.m) (h : ∀ a, Repr F A (z a) (b a) (g a))
    (hz : LinearIndependent k (fun a => (cob A).mkQ (z a))) :
    LinearIndependent k (fun a => (herrB (F.D A)).mkQ (b a, g a)) := by sorry
