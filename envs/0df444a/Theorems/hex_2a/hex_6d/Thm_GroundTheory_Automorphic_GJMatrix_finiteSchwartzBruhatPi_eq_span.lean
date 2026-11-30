-- Prove2me | Theorems.hex_2a.hex_6d.Thm_GroundTheory_Automorphic_GJMatrix_finiteSchwartzBruhatPi_eq_span
-- name    : GroundTheory.Automorphic.GJMatrix.finiteSchwartzBruhatPi_eq_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:18.157341+00:00
-- url     : https://prove2.me/theorems/2a6dc95d-c18b-5175-b189-90c089cd4b41
-- title:
--   GJMatrix: finite Schwartz Bruhat Pi eq span
-- statement:
--   The GJMatrix construction uses the finite Schwartz Bruhat Pi eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L187-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L187-L205

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {K}

theorem GroundTheory.Automorphic.GJMatrix.finiteSchwartzBruhatPi_eq_span :
    finiteSchwartzBruhatPi K (ι := ι) = Submodule.span ℂ (Set.range fun p :
      (FractionalIdeal (𝓞 K)⁰ K)ˣ × (ι → 𝔸ᶠ[K]) ↦ finiteTensor fun i ↦ cosetIndicator p.1 (p.2 i)) := by sorry
