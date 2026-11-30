-- Prove2me | Theorems.hex_0e.hex_02.Thm_GroundTheory_Automorphic_Adele2_finiteTensor2_cosetIndicator_apply
-- name    : GroundTheory.Automorphic.Adele2.finiteTensor2_cosetIndicator_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:15.18066+00:00
-- url     : https://prove2.me/theorems/0e0258f5-7a0a-4f84-b18d-99027e6b6ae9
-- title:
--   Adele2: finite Tensor2 coset Indicator apply
-- statement:
--   The Adele2 construction uses the finite Tensor2 coset Indicator apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L89-L100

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
open Classical

theorem GroundTheory.Automorphic.Adele2.finiteTensor2_cosetIndicator_apply (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (a x : Fin 2 → 𝔸ᶠ[K]) :
    finiteTensor2 (fun i ↦ cosetIndicator I (a i)) x =
      if x - a ∈ idealFiniteAdeles2 I then 1 else 0 := by sorry
