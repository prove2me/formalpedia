-- Prove2me | solution 1 for UpperTheory.V.Ws.Ch.flat_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:01:18.243907+00:00
-- url     : https://prove2.me/submissions/4d3a0e28-9b3b-42af-9758-a7a5ad5ab7dd

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_a2.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedList
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClChain
import Definitions.hex_09.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CmOfRegular
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_e5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NicePrimeEx
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Definitions.hex_c7.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ValuationCharacters_ConstOfFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Ch
namespace UpperTheory.V.Ws.Ch
theorem _root_.solution {A R : Type} [CommRing A] [CommRing R] [IsLocalRing R] (f : A →+* R) (hf : f.Flat) {q : Ideal A}
    (hq : q ∈ minimalPrimes A) (hle : q ≤ (maximalIdeal R).comap f) : ∃ Q ∈ minimalPrimes R, Q.comap f = q := by
  letI := f.toAlgebra
  haveI : Module.Flat A R := hf
  haveI : q.IsPrime := hq.1.1
  haveI : ((maximalIdeal R).comap f).IsPrime := Ideal.comap_isPrime f _
  haveI : (maximalIdeal R).LiesOver ((maximalIdeal R).comap f) := ⟨rfl⟩
  obtain ⟨P, -, hPp, hPq⟩ := Ideal.exists_ideal_le_liesOver_of_le (maximalIdeal R) hle
  haveI := hPp
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (J := P) bot_le
  refine ⟨Q, hQ, ?_⟩
  haveI : Q.IsPrime := hQ.1.1
  have hle2 : Q.comap f ≤ q := by
    rw [hPq.over]
    exact Ideal.comap_mono hQP
  exact le_antisymm hle2 (hq.2 ⟨Ideal.comap_isPrime f Q, bot_le⟩ hle2)
end UpperTheory.V.Ws.Ch
