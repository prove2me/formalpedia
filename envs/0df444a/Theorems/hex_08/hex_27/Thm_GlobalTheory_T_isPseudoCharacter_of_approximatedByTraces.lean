-- Prove2me | Theorems.hex_08.hex_27.Thm_GlobalTheory_T_isPseudoCharacter_of_approximatedByTraces
-- name    : GlobalTheory.T.isPseudoCharacter_of_approximatedByTraces
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:31.020766+00:00
-- url     : https://prove2.me/theorems/08276a85-1f53-5891-a9eb-0fa0e73c47ea
-- title:
--   T: is Pseudo Character of approximated By Traces
-- statement:
--   The T construction uses the is Pseudo Character of approximated By Traces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPseudoCharacterOfApproximatedByTracesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPseudoCharacterOfApproximatedByTracesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_56.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPseudoCharacterOfApproximatedByTraces
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_0f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPseudoCharacterOfApproximatedByTracesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPseudoCharacter_of_approximatedByTraces : ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] (a : ℕ) (T : Γ → PadicAlgCl l) (C : Set (Γ →* GL (Fin a) (PadicAlgCl l))), PolyApprox T (trc '' C) → IsPsChar a T := by sorry
