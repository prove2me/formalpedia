-- Prove2me | solution 1 for GlobalTheory.SimBound.away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:36:27.149247+00:00
-- url     : https://prove2.me/submissions/9e20afe9-c92f-4b73-acbe-a95f17265620

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_af.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupport
import Theorems.hex_34.hex_08.Thm_GlobalTheory_SimBound_valued_snd_eq_one
import Theorems.hex_1b.hex_ad.Thm_GlobalTheory_SimBound_lam_mul
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_SimBound_lam_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalTheory GlobalTheory.SimBound
namespace GlobalTheory.SimBound
theorem _root_.solution {p : ℕ} [Fact p.Prime] (G : HTGroup p) (L : G.Level) (β : G.Cˣ) (x : (AfP p ⊗[ℚ] G.C)ˣ)
    (t : (AfP p)ˣ) (hx : Triv G (AfP p) β x t) (y : grp G β) (h σ k₁ k₂ : G.GAf) (hk₁ : k₁ ∈ L.K.toSubgroup)
    (hk₂ : k₂ ∈ L.K.toSubgroup) (e : h⁻¹ * toAfF G β x t hx y * h = k₁ * σ * k₂) (w : AwayP p) :
    Valued.v (algebraMap ℚ (w.1.adicCompletion ℚ) (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)) = lam G w σ := by
  have hc : IsCompact (L.K.toSubgroup : Set G.GAf) := L.compact
  have e1 : lam G w k₁ = 1 := valued_snd_eq_one G _ hc w hk₁
  have e2 : lam G w k₂ = 1 := valued_snd_eq_one G _ hc w hk₂
  have e3 := congrArg (lam G w) e
  rw [lam_mul, lam_mul, lam_mul, lam_mul, e1, e2, one_mul, mul_one] at e3
  have e4 : lam G w (toAfF G β x t hx y) = lam G w σ := by
    rw [← e3, mul_right_comm, ← lam_mul, inv_mul_cancel, lam_one, one_mul]
  rw [← e4]
  show _ = Valued.v (AfP.eval w (algebraMap ℚ (AfP p) (((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ)))
  rw [AlgHom.commutes]
end GlobalTheory.SimBound
