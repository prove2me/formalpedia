-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.jet_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:23:06.244073+00:00
-- url     : https://prove2.me/submissions/98ef1dbd-a717-46c3-bbe1-e10a0567b9bd

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_b2.hex_e5.Thm_Formalism_FourierDecayAlt_P_NFx4_wd_eq
import Theorems.hex_56.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_wn_mono
import Theorems.hex_0e.hex_6c.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiff_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hU : IsOpen U) (h0 : ζ0 ∈ U) {Λ : (ℂ → ℂ) → E} (hΛ : JetT U ζ0 Λ)
    (hP : ∀ j l, Λ (mono ζ0 j l) = 0) : ∀ f, ContDiffOn ℝ ∞ f U → Λ f = 0 := by
  classical
  obtain ⟨ι, _, w, e, h⟩ := hΛ
  let cnt : ι → ℕ × ℕ := fun i => ((w i).count false, (w i).count true)
  have hS : ∀ c : ℕ × ℕ, ∑ i ∈ univ.filter (fun i => cnt i = c), e i = 0 := by
    intro c
    have hc := h (mono ζ0 c.1 c.2) (contDiff_mono ζ0 c.1 c.2).contDiffOn
    rw [hP] at hc
    have e1 : ∀ i, wd (w i) (mono ζ0 c.1 c.2) ζ0 • e i =
        if cnt i = c then ((c.1.factorial * c.2.factorial : ℕ) : ℂ) • e i else 0 := by
      intro i
      rw [wd_eq hU (contDiff_mono ζ0 c.1 c.2).contDiffOn (w i) h0, wn_mono]
      by_cases hi : cnt i = c
      · rw [if_pos hi, if_pos (by rw [← hi])]
      · rw [if_neg hi, if_neg (by intro h'; exact hi (by rw [h'])), zero_smul]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), ← Finset.sum_filter, ← Finset.smul_sum] at hc
    have hne : ((c.1.factorial * c.2.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    exact (smul_eq_zero.mp hc.symm).resolve_left hne
  intro f hf
  rw [h f hf, Finset.sum_congr rfl (fun i _ => by rw [wd_eq hU hf (w i) h0]),
    ← Finset.sum_fiberwise_of_maps_to (g := cnt) (t := univ.image cnt)
      (fun i _ => Finset.mem_image_of_mem cnt (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun c _ => ?_
  have e2 : ∀ i ∈ univ.filter (fun i => cnt i = c),
      wn ((w i).count false) ((w i).count true) f ζ0 • e i = wn c.1 c.2 f ζ0 • e i := by
    intro i hi
    have hi' : cnt i = c := (Finset.mem_filter.1 hi).2
    rw [← hi']
  rw [Finset.sum_congr rfl e2, ← Finset.smul_sum, hS c, smul_zero]
end Formalism.FourierDecayAlt.P.NFx4
