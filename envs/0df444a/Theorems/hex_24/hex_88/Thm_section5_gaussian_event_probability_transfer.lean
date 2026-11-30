-- Prove2me | Theorems.hex_24.hex_88.Thm_section5_gaussian_event_probability_transfer
-- name    : section5_gaussian_event_probability_transfer
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:28:01.216478+00:00
-- url     : https://prove2.me/theorems/24886b24-73a2-542b-a449-35ccbd3ef23d
-- title:
--   Gaussian event probabilities from normalized sampled amplitudes
-- statement:
--   Let $n,M\in\mathbb N$ with $M\ge1$ and $M\ge128n^2$. Put $\delta=\sqrt{4\pi/M}$, $R=M\delta/2$, and let $r_M$ round each coordinate down on the centered lattice. Let $G(x)=\prod_i\sqrt{\varphi(x_i)}$, with $\varphi$ the standard Gaussian density, and let $A_M$ be the $L^2$ normalization of $1_{(-R,R]^n}(x)G(r_M(x))$. For every measurable $S\subseteq\mathbb R^n$,
--
--   $$\left|\int_S|A_M(x)|^2\,dx-\Pr_{X\sim N(0,I_n)}(X\in S)\right|\le8n\sqrt{32/M}+4\sqrt{2n}\,e^{-\pi M/4}.$$
--
--   This gives an eventwise probability comparison between the normalized sampled amplitude and the continuous Gaussian law.
-- source:
--   Original Gaussian probability-transfer result for Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Section 5. Formalization: Solutions/Section5GaussianProbabilityTransfer.lean, lines 38–63.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_14.hex_e6.Def_Section5Verified_Section5GaussianProbabilityTransfer
import Definitions.hex_3d.hex_4c.Def_Section5Verified_Section5GaussianSampling
import Definitions.hex_8c.hex_05.Def_Section5Verified_Section5GaussianTail
import Definitions.hex_4f.hex_58.Def_Section5Verified_Section5HermiteFoundations
import Mathlib
import Theorems.hex_88.hex_a2.Thm_section5_continuous_event_stability
import Theorems.hex_0e.hex_89.Thm_section5_gaussian_pi_density
import Theorems.hex_21.hex_ea.Thm_section5_gaussian_sampling_full
import Theorems.hex_68.hex_ad.Thm_section5_l2_norm_sq
import Theorems.hex_a3.hex_94.Thm_section5_sampled_gaussian_toLp_ne_zero
set_option autoImplicit false
open MeasureTheory

theorem section5_gaussian_event_probability_transfer (n M : ℕ) (hM : 0 < M)
    (hsize : 128*(n:ℝ)^2 ≤ M) (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    |(∫ x in s, ‖section5_normalized_sampled_gaussian n M hM x‖^2
      ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ))))-
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).real s| ≤
      8*n*Real.sqrt (32/M)+4*Real.sqrt (2*n)*Real.exp (-Real.pi*M/4) := by sorry
