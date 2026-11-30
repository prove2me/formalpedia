-- Prove2me | Theorems.hex_19.hex_1a.Thm_GroundTheory_Automorphic_Adele2_finiteSchwartzBruhat2_eq_span
-- name    : GroundTheory.Automorphic.Adele2.finiteSchwartzBruhat2_eq_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:16:28.671634+00:00
-- url     : https://prove2.me/theorems/191ac246-86b0-5440-9bcf-ad3efc9f362d
-- title:
--   Adele2: finite Schwartz Bruhat2 eq span
-- statement:
--   The Adele2 construction uses the finite Schwartz Bruhat2 eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L177-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L177-L186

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

theorem GroundTheory.Automorphic.Adele2.finiteSchwartzBruhat2_eq_span :
    finiteSchwartzBruhat2 K = Submodule.span ℂ (Set.range fun p : (FractionalIdeal (𝓞 K)⁰ K)ˣ ×
      (Fin 2 → 𝔸ᶠ[K]) ↦ finiteTensor2 fun i ↦ cosetIndicator p.1 (p.2 i)) := by sorry
