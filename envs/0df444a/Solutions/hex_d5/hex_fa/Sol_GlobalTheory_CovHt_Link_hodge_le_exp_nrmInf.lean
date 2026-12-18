-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.hodge_le_exp_nrmInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T04:15:51.700804+00:00
-- url     : https://prove2.me/submissions/a365f612-0038-4c50-a1fd-4946774a1458

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGapStatement
import Definitions.hex_d4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxGapLeConstMul
import Definitions.hex_e0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteNormSqExponentialBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_7b.hex_e2.Thm_GlobalTheory_T_approx_gap_le_const_mul
import Theorems.hex_df.hex_0c.Thm_GlobalTheory_T_inf_sq_norm_eq_exp_gap
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
namespace GlobalTheory.CovHt.Link
theorem _root_.solution : Hypotheses2 → HypothesesH → RegSt → ∀ (D : D7) (O : Setup D) (x : ToroidalCompactificationData O.s) (P : Mean4O.PolOf x O.Φ), O.CoreWith x P → 2 < D.R.f * (O.N - 1) → ∀ u : AllWt.Weight O.S.Dw, (∀ τ, StrictAnti (u τ)) → ∀ B : ℝ, 2 ≤ B → ∀ k : O.s.Comp, ∃ C : ℝ, ∀ᶠ r : ℚ in 𝓝[>] 0, ∀ τ : ℕ, 1 ≤ τ → ∀ f ∈ (mbarOf P B (wtR O.L u) r k).secs τ, ∀ (σ : D.what₂.LL →+* ℂ), ∀ y ∈ offBd O.Φ k σ, infSq O.Φ k x (τ • u) σ f y ≤ (Real.exp (C * r * τ) * (mbarOf P B (wtR O.L u) r k).nrmInf σ τ f y) ^ 2 := by
  intro h2 hH hR D O x P hc hdim u hu B hB k
  obtain ⟨C, hC⟩ := GlobalTheory.T.approx_gap_le_const_mul h2 hH hR D O x P hc hdim u hu B hB k
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with r hr hr0
  intro τ hτ f hf σ y hy
  rw [GlobalTheory.T.inf_sq_norm_eq_exp_gap D O.A O.N O.j O.S O.κ O.s O.Φ O.L x P B u r hr0 k τ hτ f hf σ y hy]
  have h1 := hr σ y hy
  have h0 : (0:ℝ) ≤ τ := by positivity
  have h3 : 2 * (τ:ℝ) * apxGap O.Φ O.L x P B u r k σ y ≤ 2 * (C * r * τ) := by nlinarith
  calc _ ≤ (mbarOf P B (wtR O.L u) r k).nrmInf σ τ f y ^ 2 * Real.exp (2 * (C * r * τ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (sq_nonneg _)
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
end GlobalTheory.CovHt.Link
