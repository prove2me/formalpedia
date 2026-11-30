-- Prove2me | Theorems.hex_28.hex_ed.Thm_GlobalTheory_CompanionTheory_Glob_finite_cohomology_one_of_finite_cocycles
-- name    : GlobalTheory.CompanionTheory.Glob.finite_cohomology_one_of_finite_cocycles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:59:39.022241+00:00
-- url     : https://prove2.me/theorems/28edb1c7-123f-520b-88ca-e8c43edd4bfb
-- title:
--   Glob: finite cohomology one of finite cocycles
-- statement:
--   The Glob construction uses the finite cohomology one of finite cocycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteH1OfFiniteCrossedHoms.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteH1OfFiniteCrossedHoms.lean#L62-L89

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_4c.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Glob
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual

theorem GlobalTheory.CompanionTheory.Glob.finite_cohomology_one_of_finite_cocycles :
    ∀ (k G : Type) [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (A : Rep.{0} k G) [IsDiscreteRep A],
      {f : G → A.V | IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + A.ρ g (f h)}.Finite →
        Finite (cohomology A 1) := by sorry
