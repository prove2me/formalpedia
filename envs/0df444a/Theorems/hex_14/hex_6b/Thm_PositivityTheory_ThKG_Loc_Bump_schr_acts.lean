-- Prove2me | Theorems.hex_14.hex_6b.Thm_PositivityTheory_ThKG_Loc_Bump_schr_acts
-- name    : PositivityTheory.ThKG.Loc.Bump.schr_acts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T23:13:13.614577+00:00
-- url     : https://prove2.me/theorems/146b16d3-abf3-59df-b43a-c267edb49b67
-- title:
--   Bump: schr acts
-- statement:
--   The Bump construction uses the schr acts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/ArchHeisOf.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/ArchHeisOf.lean#L45-L66

import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_3b.hex_22.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchHeisOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open scoped Classical
variable {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKG.Loc.Bump.schr_acts {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (a b : κ → AF F) (ha : At (evI F) a) (hb : At (evI F) b) (f : SInf F κ) :
    Acts (evI F) (schr ψ (a, b)) f ⇑(ψ (⅟(2 : AF F) * (a ⬝ᵥ b)) • SchwartzMap.smulLeftCLM ℂ
      (ex (LinearMap.toContinuousLinearMap (lf fun i => evI F (b i)))) (SchwartzMap.compSubConstCLM ℂ (-fun i => evI F (a i)) f)) := by sorry
