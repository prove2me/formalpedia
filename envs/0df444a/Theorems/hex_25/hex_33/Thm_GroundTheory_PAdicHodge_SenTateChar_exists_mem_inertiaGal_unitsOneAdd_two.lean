-- Prove2me | Theorems.hex_25.hex_33.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_mem_inertiaGal_unitsOneAdd_two
-- name    : GroundTheory.PAdicHodge.SenTateChar.exists_mem_inertiaGal_unitsOneAdd_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:01:21.049082+00:00
-- url     : https://prove2.me/theorems/25335f8d-08d5-554c-9822-9699199dc30c
-- title:
--   Sen Tate Char: exists mem inertia Gal units One Add two
-- statement:
--   The Sen Tate Char construction uses the exists mem inertia Gal units One Add two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharClosure.lean#L39-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharClosure.lean#L39-L63

import Mathlib
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_a6.hex_44.Def_GroundTheory_PAdicHodge_NormalizedTraceClosure
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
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
open IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]
open GroundTheory.PAdicHodge.SenTateChar
open SenTateChar

theorem GroundTheory.PAdicHodge.SenTateChar.exists_mem_inertiaGal_unitsOneAdd_two (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ) (hη : Continuous η)
    (hinf : (η '' (inertiaGal K : Set Gal(PadicAlgCl p/K))).Infinite) :
    ∃ τ ∈ inertiaGal K, η τ ∈ unitsOneAdd p 2 ∧ η τ ≠ 1 := by sorry
