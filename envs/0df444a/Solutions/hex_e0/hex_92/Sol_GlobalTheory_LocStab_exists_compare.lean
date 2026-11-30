-- Prove2me | solution 1 for GlobalTheory.LocStab.exists_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:41:45.303522+00:00
-- url     : https://prove2.me/submissions/e97a17c6-aff7-457a-88ec-99d30bd921ad

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocStab
theorem _root_.solution (v : HeightOneSpectrum (𝓞 E)) (a b : 𝓞 E) :
    ∃ d t : 𝓞 E, d ∉ v.asIdeal ∧ (d * b = t * a ∨ d * a = t * b) := by

  haveI := v.isPrime
  let Rv := Localization.AtPrime v.asIdeal
  haveI : IsDiscreteValuationRing Rv :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 E) v.ne_bot Rv
  obtain ⟨q, hq⟩ := ValuationRing.cond (algebraMap (𝓞 E) Rv a) (algebraMap (𝓞 E) Rv b)
  obtain ⟨⟨t, d⟩, hq'⟩ := IsLocalization.surj v.asIdeal.primeCompl q
  have hinj := IsLocalization.injective Rv (Ideal.primeCompl_le_nonZeroDivisors v.asIdeal)
  rcases hq with h | h
  · refine ⟨d, t, d.2, Or.inl (hinj ?_)⟩
    rw [map_mul, map_mul, ← hq', ← h]
    ring
  · refine ⟨d, t, d.2, Or.inr (hinj ?_)⟩
    rw [map_mul, map_mul, ← hq', ← h]
    ring
end GlobalTheory.LocStab
