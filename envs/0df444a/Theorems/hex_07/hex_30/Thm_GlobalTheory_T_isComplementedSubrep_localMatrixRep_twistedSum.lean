-- Prove2me | Theorems.hex_07.hex_30.Thm_GlobalTheory_T_isComplementedSubrep_localMatrixRep_twistedSum
-- name    : GlobalTheory.T.isComplementedSubrep_localMatrixRep_twistedSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:44:29.115292+00:00
-- url     : https://prove2.me/theorems/07308614-4c68-52c5-8b69-844c2e770200
-- title:
--   T: is Complemented Subrep local Matrix Rep twisted Sum
-- statement:
--   The T construction uses the is Complemented Subrep local Matrix Rep twisted Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsComplementedSubrepLocalMatrixRepTwistedSumStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsComplementedSubrepLocalMatrixRepTwistedSumStatement.lean#L9-L13

import Mathlib
import Definitions.hex_04.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplementedSubrepLocalMatrixRepTwistedSum
import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplementedSubrepLocalMatrixRepTwistedSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isComplementedSubrep_localMatrixRep_twistedSum : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r →
    ∀ (Xs : Set (D.nd.X i)) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (k : ℕ) (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hSub : SubTw i r Xs M),
      IsSummandTw i w hw r Xs (locU i w hw M hSub.1) := by sorry
