-- Prove2me | solution 1 for PositivityTheory.KB.PrincipalPrimes.finite_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:55:16.105837+00:00
-- url     : https://prove2.me/submissions/eadbf118-d816-4b47-be20-7237a3303af5

import Mathlib
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_59.hex_bc.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_ExistsPrimeAbsNormOfHasDirichletDensity
import Definitions.hex_e6.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrincipalPrimes_ExistsPrincipal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.PrincipalPrimes
namespace PositivityTheory.KB.PrincipalPrimes
theorem _root_.solution (L : Type) [Field L] [NumberField L] (B : ℕ) :
    {v : HeightOneSpectrum (𝓞 L) | Ideal.absNorm v.asIdeal ≤ B}.Finite :=
  Set.Finite.preimage (f := fun v : HeightOneSpectrum (𝓞 L) => v.asIdeal)
    (fun _ _ _ _ h => HeightOneSpectrum.ext h) (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 L) B)
end PositivityTheory.KB.PrincipalPrimes
