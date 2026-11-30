-- Prove2me | Theorems.hex_00.hex_a6.Thm_Formalism_REAL_factorAction_adjoint
-- name    : Formalism.REAL.factorAction_adjoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T10:21:11.369959+00:00
-- url     : https://prove2.me/theorems/00a6d6ee-02fc-4099-992b-c0f8264afa84
-- title:
--   REAL: factor Action adjoint
-- statement:
--   The REAL construction uses the factor Action adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/NoncompactGeneratorRaisesPfil.lean#L413-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/NoncompactGeneratorRaisesPfil.lean#L413-L425

import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b5.hex_34.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_NoncompactGeneratorRaisesPfil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Finset
noncomputable section
open Formalism Formalism.REAL
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}

theorem Formalism.REAL.factorAction_adjoint {j : ℕ} (i : Fin j) (a b : Fin n) (F G : Arr V n j) :
    ⟪factorAction i a b F, G⟫_ℂ = ⟪F, factorAction i b a G⟫_ℂ := by sorry
