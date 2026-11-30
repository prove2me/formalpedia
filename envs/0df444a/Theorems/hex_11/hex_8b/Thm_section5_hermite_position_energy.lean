-- Prove2me | Theorems.hex_11.hex_8b.Thm_section5_hermite_position_energy
-- name    : section5_hermite_position_energy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:12:41.252845+00:00
-- url     : https://prove2.me/theorems/118b8656-bfc9-585b-a4bf-4b908803e273
-- title:
--   Position energy of a finite Hermite expansion
-- statement:
--   Let $D\in\mathbb N$ and $c_k\in\mathbb R$ for $0\le k<D$. Write $\psi_k(x)=\sqrt{\varphi(x)}H_k(x)/\sqrt{k!}$ for the normalized Hermite wavefunctions, where $\varphi$ is the standard Gaussian density and $H_k$ is the probabilists' Hermite polynomial, and put $F_c=\sum_{k<D}c_k\psi_k$. Then
--
--   $$\int_{\mathbb R}x^2|F_c(x)|^2\,dx\le4(D+1)\sum_{k<D}c_k^2.$$
--
--   This bounds the second position moment throughout the truncated Hermite subspace, allowing uniform control of spatial truncation errors.
-- source:
--   Original auxiliary Hermite-energy estimate for Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Section 5.1 and Appendix D. Formalization: Solutions/Section5HermiteWavefunctions.lean, lines 302–328.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_4f.hex_58.Def_Section5Verified_Section5HermiteFoundations
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Mathlib
import Theorems.hex_dc.hex_1d.Thm_Aux_w_53_hermite_x_mul_h1D_eq
import Theorems.hex_9d.hex_41.Thm_section5_hermite_lower_integral_sq
import Theorems.hex_c7.hex_13.Thm_section5_wave_sum_integrable_product
import Theorems.hex_fe.hex_f8.Thm_section5_wave_sum_product_integral
set_option autoImplicit false
open MeasureTheory Aux_w_53_hermite

theorem section5_hermite_position_energy {D : ℕ} (c : Fin D → ℝ) :
    (∫ x : ℝ, x^2*(section5_hermite_series c x)^2) ≤ 4*(D+1)*∑ k, (c k)^2 := by sorry
