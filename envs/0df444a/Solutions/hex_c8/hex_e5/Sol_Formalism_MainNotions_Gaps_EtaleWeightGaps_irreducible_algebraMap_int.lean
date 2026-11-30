-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.irreducible_algebraMap_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:08.988327+00:00
-- url     : https://prove2.me/submissions/4a9da982-a12a-458b-8894-67a366225d62

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
section Compl
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
private lemma irreducible_algebraMap_int_lemma (x : v.adicCompletionIntegers K) :
    IsUnit x ↔ Valued.v (x : v.adicCompletion K) = 1 := by
  rw [ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring Valued.v).symm.eq_one_iff_eq_one
end Compl
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
section Lat
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)
end Lat
section Quot
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)
end Quot
end Formalism.MainNotions.Gaps.EtaleWeightGaps
end
end

set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {π : R} (h : v.intValuation π = WithZero.exp (-1)) :
    Irreducible (algebraMap R (v.adicCompletionIntegers K) π) := by
  have hv : Valued.v ((algebraMap R (v.adicCompletionIntegers K) π : v.adicCompletionIntegers K) :
      v.adicCompletion K) = WithZero.exp (-1) := by
    rw [valued_algebraMap_int]
    exact h
  refine ⟨fun hu => ?_, ?_⟩
  · rw [irreducible_algebraMap_int_lemma, hv] at hu
    have h1 : (-1 : ℤ) = 0 := WithZero.exp_inj.mp (hu.trans WithZero.exp_zero.symm)
    omega
  · intro y z hyz
    have hy : Valued.v (y : v.adicCompletion K) ≤ 1 :=
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers R K v).mp y.2
    have hz : Valued.v (z : v.adicCompletion K) ≤ 1 :=
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers R K v).mp z.2
    rw [hyz] at hv
    have hyz' : Valued.v (y : v.adicCompletion K) * Valued.v (z : v.adicCompletion K) = WithZero.exp (-1) := by
      rw [← map_mul]
      exact hv
    have hy0 : Valued.v (y : v.adicCompletion K) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hyz'
      exact WithZero.exp_ne_zero hyz'.symm
    have hz0 : Valued.v (z : v.adicCompletion K) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hyz'
      exact WithZero.exp_ne_zero hyz'.symm
    have hm : (Valued.v (y : v.adicCompletion K)).log ≤ 0 := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hy0, WithZero.exp_zero]
      exact hy
    have hn : (Valued.v (z : v.adicCompletion K)).log ≤ 0 := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hz0, WithZero.exp_zero]
      exact hz
    rw [← WithZero.exp_log hy0, ← WithZero.exp_log hz0, ← WithZero.exp_add, WithZero.exp_inj] at hyz'
    by_cases hm0 : (Valued.v (y : v.adicCompletion K)).log = 0
    · left
      rw [irreducible_algebraMap_int_lemma, ← WithZero.exp_log hy0, hm0, WithZero.exp_zero]
    · right
      have hn0 : (Valued.v (z : v.adicCompletion K)).log = 0 := by omega
      rw [irreducible_algebraMap_int_lemma, ← WithZero.exp_log hz0, hn0, WithZero.exp_zero]
end Formalism.MainNotions.Gaps.EtaleWeightGaps
