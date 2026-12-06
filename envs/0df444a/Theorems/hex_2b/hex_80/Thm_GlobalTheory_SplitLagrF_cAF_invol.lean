-- Prove2me | Theorems.hex_2b.hex_80.Thm_GlobalTheory_SplitLagrF_cAF_invol
-- name    : GlobalTheory.SplitLagrF.cAF_invol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:47:06.323315+00:00
-- url     : https://prove2.me/theorems/2b80ce73-060c-5074-94ac-4283b4a547d3
-- title:
--   Split Lagr F: c AF invol
-- statement:
--   The Split Lagr F construction uses the c AF invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/CAFInvol.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/CAFInvol.lean#L154-L160

import Mathlib
import Definitions.hex_a8.hex_85.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceSiegelLawDiagonalLagrangianCharacterIm
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF

theorem GlobalTheory.SplitLagrF.cAF_invol {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (h : IsCMExt F E σ) (z : AEF F E) : cAF σ (cAF σ z) = z := by sorry
