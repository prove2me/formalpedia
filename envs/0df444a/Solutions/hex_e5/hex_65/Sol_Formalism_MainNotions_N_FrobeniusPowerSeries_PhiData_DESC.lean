-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.DESC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:02:15.550893+00:00
-- url     : https://prove2.me/submissions/86fb7e0b-afe5-4920-9cc2-94815e50e2a5

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_ab.hex_c2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContD_alg_C
import Theorems.hex_f2.hex_7b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_exists_retraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (f g : O⟦X⟧) (k : ℕ)
    (h : P.φ f ∈ Ideal.span {C ϖ ^ k, P.φ g}) : f ∈ Ideal.span {C ϖ ^ k, g} := by
  obtain ⟨lam, hlam1, hlam2⟩ := P.exists_retraction hϖ
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  rw [Ideal.mem_span_pair]
  refine ⟨lam a, lam b, ?_⟩
  have e1 : a * C ϖ ^ k = P.φ (C ϖ ^ k) * a := by rw [map_pow, ContD.alg_C, mul_comm]
  have e2 : b * P.φ g = P.φ g * b := mul_comm _ _
  calc lam a * C ϖ ^ k + lam b * g = lam (P.φ (C ϖ ^ k) * a) + lam (P.φ g * b) := by
        rw [hlam1, hlam1]; ring
    _ = lam (a * C ϖ ^ k + b * P.φ g) := by rw [map_add, e1, e2]
    _ = lam (P.φ f) := by rw [hab]
    _ = f := hlam2 f
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
