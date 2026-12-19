-- Prove2me | Theorems.hex_45.hex_48.Thm_GroundTheory_PAdicHodge_ACris_iterate_phiPlus_pow
-- name    : GroundTheory.PAdicHodge.ACris.iterate_phiPlus_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:33:15.677992+00:00
-- url     : https://prove2.me/theorems/45480b99-7648-5f8b-bc6e-b51a1130088a
-- title:
--   ACris: iterate phi Plus pow
-- statement:
--   The ACris construction uses the iterate phi Plus pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L154-L156

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)

theorem GroundTheory.PAdicHodge.ACris.iterate_phiPlus_pow (n k : ℕ) (z : BCrisPlus F p) :
    (phiPlus F p)^[n] (z ^ k) = ((phiPlus F p)^[n] z) ^ k := by sorry
