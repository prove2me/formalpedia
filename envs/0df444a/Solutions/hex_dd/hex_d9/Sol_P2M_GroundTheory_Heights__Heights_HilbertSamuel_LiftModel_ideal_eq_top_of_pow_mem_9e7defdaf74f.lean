-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_ideal_eq_top_of_pow_mem_9e7defdaf74f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:05:59.243301+00:00
-- url     : https://prove2.me/submissions/d9398527-332b-4ced-a31a-8f2106ce8f2a

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LiftModel
theorem _root_.solution {A : Type} [CommRing A] (J : Ideal A) {m : ℕ} (hm0 : m ≠ 0) (e : ℕ)
    (hm : (m : A) ^ e ∈ J) (hp : ∀ p ∈ m.primeFactors, J ⊔ Ideal.span {(p : A)} = ⊤) : J = ⊤ := by
  by_contra hJ
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  have hmM : (m : A) ∈ M := hM.isPrime.mem_of_pow_mem e (hJM hm)
  rw [Nat.prod_primeFactors_pow_factorization hm0, Nat.cast_prod] at hmM
  obtain ⟨p, hp', hpM⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hM.isPrime)).mp hmM
  rw [Nat.cast_pow] at hpM
  have h1 : (p : A) ∈ M := hM.isPrime.mem_of_pow_mem _ hpM
  have hle : J ⊔ Ideal.span {(p : A)} ≤ M := sup_le hJM ((Ideal.span_singleton_le_iff_mem M).mpr h1)
  rw [hp p hp'] at hle
  exact hM.ne_top (top_le_iff.mp hle)
end LiftModel
end GroundTheory.Heights₂.Heights.HilbertSamuel
