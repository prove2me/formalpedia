-- Prove2me | Theorems.hex_37.hex_f4.Thm_GroundTheory_Global_Elliptic_mem_idealLattice
-- name    : GroundTheory.Global.Elliptic.mem_idealLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:48:35.53716+00:00
-- url     : https://prove2.me/theorems/37f45b24-e0a0-5f84-9a30-dc26d28f1de6
-- title:
--   Elliptic: mem ideal Lattice
-- statement:
--   The Elliptic construction uses the mem ideal Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L17-L19

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)

theorem GroundTheory.Global.Elliptic.mem_idealLattice {I : FractionalIdeal (𝓞 K)⁰ K} {z : ℂ} :
    z ∈ idealLattice σ I ↔ ∃ x ∈ I, σ x = z := by sorry
