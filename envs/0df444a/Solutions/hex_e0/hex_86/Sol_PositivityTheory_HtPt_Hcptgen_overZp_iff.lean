-- Prove2me | solution 1 for PositivityTheory.HtPt.Hcptgen.overZp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:43.134014+00:00
-- url     : https://prove2.me/submissions/9dfde8a0-9058-4557-b17d-09650149a13e

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_b6.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantSmoothMapCoords
import Definitions.hex_a8.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldRatioGenerators
import Definitions.hex_fa.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosedStatement
import Definitions.hex_10.hex_a7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenChart
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Hcptgen
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace PositivityTheory.HtPt.Hcptgen
theorem _root_.solution {p : ℕ} (hp : p.Prime) (q : Cpt ξ) :
    (∀ r : ℕ, r.Prime → InFibre ξ r q → r = p) ↔ ∀ b : ℕ, ¬ p ∣ b → unitAt ξ q (b : Ω) := by
  constructor
  · intro hq b hb
    induction b using Nat.recOnMul with
    | zero => exact absurd (dvd_zero p) hb
    | one =>
      rw [Nat.cast_one]
      exact ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
    | prime r hr =>
      by_contra h
      exact hb (by rw [hq r hr h])
    | mul a b iha ihb =>
      have ha := iha fun h => hb (h.mul_right b)
      have hb' := ihb fun h => hb (h.mul_left a)
      rw [Nat.cast_mul]
      exact ⟨mul_ne_zero ha.1 hb'.1, mul_mem ha.2.1 hb'.2.1, by
        rw [mul_inv]; exact mul_mem ha.2.2 hb'.2.2⟩
  · intro h r hr hf
    by_contra hne
    exact hf (h r fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hr).1 hd).symm)
end PositivityTheory.HtPt.Hcptgen
