-- Prove2me | solution 1 for Formalism.L2.Ker.thInd_eq_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:27:59.205459+00:00
-- url     : https://prove2.me/submissions/2d46b0ec-b9b2-4d21-9f19-817371491928

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_b0.hex_10.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThind
import Theorems.hex_a1.hex_32.Thm_Formalism_L2_Ker_heisHyp_of
import Theorems.hex_ff.hex_e4.Thm_Formalism_L2_Ker_liftIndep_of
import Theorems.hex_6a.hex_70.Thm_Formalism_L2_Ker_opU_smul
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_e0.hex_0c.Thm_Formalism_L2_Ker_twist_induced_vanish
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
variable {X : Fields} (A : Amb X) {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 X.E)))
  (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
namespace Formalism.L2.Ker
theorem _root_.solution (hLa : A.LaHyp a b S) (hN : IsSdLat N) (hN' : IsSdLat N') (c : ℕ) (hc : 0 < c) (x s : HomE X.E a b)
    (hs : A.IsLift S N N' c x s) (hv : 0 < volC A.AA S N N') (z : VCx X.Tau a b) :
    A.thInd S N N' c x z =
      ((repsOf (BC (X.embC A.σ₀) A.δ A.AA S N N' c) (LamC (X.embC A.σ₀) A.δ A.AA N N' ⊓ AC (X.embC A.σ₀) A.δ A.AA S N N' c)).card : ℂ)⁻¹ *
        (alV A.d A.sc (embH (X.embC A.σ₀) A.δ s) *
          opU (HV A.sc) (-(embH (X.embC A.σ₀) A.δ s))
            (sumU (HV A.sc) (alV A.d A.sc) (repsOf (LamC (X.embC A.σ₀) A.δ A.AA N N') (BC (X.embC A.σ₀) A.δ A.AA S N N' c)) (A.e a b N N')) z) := by
  have hH := heisHyp_of A a b S hLa
  obtain ⟨-, hlev⟩ := hH.2.2.2.2 N N' hN hN'
  obtain ⟨hSc, hr1, hr2, -⟩ := hlev c hc
  rw [liftIndep_of A a b S hH N N' c x s hN hN' hc hs z]
  unfold xiInd
  have h1 := twist_induced_vanish _ _ _ _ _ _ hSc _ _ (repsOf_spec _ _ hr1) (repsOf_spec _ _ hr2) (volC A.AA S N N') (A.e a b N N')
  rw [funext h1, opU_smul]
  have h2 : ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) * ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) = ((volC A.AA S N N' : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv.le]
  have h3 : ((Real.sqrt (volC A.AA S N N') : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hv).ne'
  rw [← h2]
  field_simp
end Formalism.L2.Ker
