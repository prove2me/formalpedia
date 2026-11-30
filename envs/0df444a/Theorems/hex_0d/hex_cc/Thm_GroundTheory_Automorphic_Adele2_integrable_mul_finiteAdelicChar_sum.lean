-- Prove2me | Theorems.hex_0d.hex_cc.Thm_GroundTheory_Automorphic_Adele2_integrable_mul_finiteAdelicChar_sum
-- name    : GroundTheory.Automorphic.Adele2.integrable_mul_finiteAdelicChar_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:41:03.288161+00:00
-- url     : https://prove2.me/theorems/0dcc6b29-1698-56f3-b09d-32fd6c176014
-- title:
--   Adele2: integrable mul finite Adelic Char sum
-- statement:
--   The Adele2 construction uses the integrable mul finite Adelic Char sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L197-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L197-L201

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing Matrix nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Automorphic.Adele2.integrable_mul_finiteAdelicChar_sum {f : (Fin 2 → 𝔸ᶠ[K]) → ℂ}
    (hf : Integrable f (finiteMeasure2 K)) (y : Fin 2 → 𝔸ᶠ[K]) :
    Integrable (fun x ↦ f x * (finiteAdelicChar K (∑ i, x i * y i) : ℂ)) (finiteMeasure2 K) := by sorry
