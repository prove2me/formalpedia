-- Prove2me | Theorems.hex_18.hex_2b.Thm_GlobalTheory_T_cutCongruenceVal_eq_heckeValueIdealOffSupportVal
-- name    : GlobalTheory.T.cutCongruenceVal_eq_heckeValueIdealOffSupportVal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:28:55.716123+00:00
-- url     : https://prove2.me/theorems/182b4353-f771-542e-8c1a-9af6c58a22e2
-- title:
--   T: cut Congruence Val eq hecke Value Ideal Off Support Val
-- statement:
--   The T construction uses the cut Congruence Val eq hecke Value Ideal Off Support Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CutCongruenceValEqHeckeValueIdealOffSupportValStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CutCongruenceValEqHeckeValueIdealOffSupportValStatement.lean#L6-L7

import Mathlib
import Definitions.hex_47.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCongruenceValEqHeckeValueIdealOffSupportVal
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCongruenceValEqHeckeValueIdealOffSupportValStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cutCongruenceVal_eq_heckeValueIdealOffSupportVal : ∀ (D : D7) (i : D.nd.Loc) (Xs : Set (D.nd.X i)) (π : D.nd.X i), PairedCharacterCondition.CongruenceModules.vccCut i Xs π = GlobalTheory.Cut.vccOff i Xs π := by sorry
