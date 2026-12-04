-- Prove2me | Theorems.hex_3d.hex_fe.Thm_GlobalTheory_HeightCounting_FitTw_val_sq_nonsplit
-- name    : GlobalTheory.HeightCounting.FitTw.val_sq_nonsplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:53:15.503233+00:00
-- url     : https://prove2.me/theorems/3dfe1194-16cd-530a-8bfa-12b77715a981
-- title:
--   Fit Tw: val sq nonsplit
-- statement:
--   The Fit Tw construction uses the val sq nonsplit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L57-L69

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HeightCounting.FitTw.val_sq_nonsplit (D : D7) {χ : HChar D.host.E} (ht : χ.TrivOn D.host.F) {v : PlE D.host} (hu : χ.UnrAt v)
    (hv : ¬ IsSplitPl D.host v) : χ.val v ^ 2 = 1 := by sorry
