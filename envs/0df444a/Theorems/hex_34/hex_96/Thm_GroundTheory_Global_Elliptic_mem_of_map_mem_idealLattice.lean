-- Prove2me | Theorems.hex_34.hex_96.Thm_GroundTheory_Global_Elliptic_mem_of_map_mem_idealLattice
-- name    : GroundTheory.Global.Elliptic.mem_of_map_mem_idealLattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:21.098314+00:00
-- url     : https://prove2.me/theorems/3496828d-9370-52bf-b5ae-6bedcbd4184b
-- title:
--   Elliptic: mem of map mem ideal Lattice
-- statement:
--   The Elliptic construction uses the mem of map mem ideal Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L25-L28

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

theorem GroundTheory.Global.Elliptic.mem_of_map_mem_idealLattice {I : FractionalIdeal (𝓞 K)⁰ K} {x : K}
    (hx : σ x ∈ idealLattice σ I) : x ∈ I := by sorry
