-- Prove2me | solution 1 for GlobalTheory.BK.AhatEq.toAhat_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:08:53.361654+00:00
-- url     : https://prove2.me/submissions/1433e24d-26c4-4c9e-8a57-1dc371c3ade5

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_15.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTaylor
import Theorems.hex_6a.hex_46.Thm_GlobalTheory_BK_AhatEq_pow_dvd_derivative
import Theorems.hex_fd.hex_50.Thm_GlobalTheory_BK_AhatEq_derAl_incl
import Theorems.hex_db.hex_24.Thm_P2M_GlobalTheory_BK_eval__complDer_b09f22741579


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.AhatEq
variable (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
variable [NeZero e]
variable [CompleteSpace K]
namespace GlobalTheory.BK.AhatEq
theorem _root_.solution (x : (AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : K)))⟦X⟧) :
    toAhat O K l e (PowerSeries.derivative _ x) = dHat O K l e (toAhat O K l e x) := by
  refine AdicCompletion.ext_evalₐ fun m => ?_
  have H := sameJets_taylor (separable_E K l e)
  have hX := associated_taylor (separable_E K l e)
  obtain ⟨g, h, hg⟩ := H.div (m + 1) x
  have h1 := Dvd.intro h (sub_eq_iff_eq_add'.2 hg).symm
  have h2 := evalₐ_complDer _ (derAl O K l) (evalₐ_theta (incl_E O K l e) H h1)
  refine Eq.trans ?_ h2.symm
  have h3 := pow_dvd_derivative ((hX.pow_pow (n := m + 1)).symm.dvd.trans h1)
  rw [map_sub] at h3
  have h4 := evalₐ_theta (incl_E O K l e) H (m := m) (x := PowerSeries.derivative _ x)
    (g := Polynomial.derivative g) ((hX.pow_pow (n := m)).dvd.trans
      (by convert h3 using 2; exact (derivative_taylor _ g).symm))
  exact h4.trans (congrArg _ (derAl_incl O K l g).symm)
end GlobalTheory.BK.AhatEq
