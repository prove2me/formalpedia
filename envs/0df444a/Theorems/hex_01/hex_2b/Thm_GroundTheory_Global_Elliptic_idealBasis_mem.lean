-- Prove2me | Theorems.hex_01.hex_2b.Thm_GroundTheory_Global_Elliptic_idealBasis_mem
-- name    : GroundTheory.Global.Elliptic.idealBasis_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:23.330803+00:00
-- url     : https://prove2.me/theorems/012bfcba-5181-5c33-9369-c87eccf4a9d6
-- title:
--   Elliptic: ideal Basis mem
-- statement:
--   The Elliptic construction uses the ideal Basis mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L117-L119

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
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
omit [IsTotallyComplex K]

theorem GroundTheory.Global.Elliptic.idealBasis_mem (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (i : Fin 2) :
    idealBasis hK I i ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by sorry
