-- Prove2me | Theorems.hex_02.hex_b9.Thm_Formalism_MainNotions_PlaneGram_fock_zero_left
-- name    : Formalism.MainNotions.PlaneGram.fock_zero_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T10:08:03.203864+00:00
-- url     : https://prove2.me/theorems/02b9494d-ec16-4cb2-9499-cba4b11a35a8
-- title:
--   Plane Gram: fock zero left
-- statement:
--   The Plane Gram construction uses the fock zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/FockMonomialRight.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/FockMonomialRight.lean#L130-L131

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_d0.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapCastMono
import Definitions.hex_6c.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_FockMonomialRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K]
variable {σ : Type}

theorem Formalism.MainNotions.PlaneGram.fock_zero_left (G : MvPolynomial σ K) : fock 0 G = 0 := by sorry
