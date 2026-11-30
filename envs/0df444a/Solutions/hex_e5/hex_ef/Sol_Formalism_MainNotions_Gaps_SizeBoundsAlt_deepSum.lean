-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.deepSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:29:10.133361+00:00
-- url     : https://prove2.me/submissions/e23ecb55-931c-4154-9ee1-8ffb75b923d3

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_09.hex_4c.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_deep_size
import Theorems.hex_ea.hex_5f.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_log_sup_sum_le_of_nonvanishing_det_limit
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
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (M : Submodule (𝓞 K) V) {ρ : ℕ} (z : Fin ρ → (ι →₀ ℕ) →₀ V)
    (c : HeightOneSpectrum (𝓞 K) → ℝ) (hc0 : ∀ la, 0 ≤ c la) (hG : GaussLe M z c)
    (hW : ∃ φ : Fin ρ → V →ₗ[K] K, detPoly φ z ≠ 0)
    {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ} (Hm : Herm N2 dH) (C0 : ℝ) (hC0 : 0 < C0)
    (hT : ∀ Ctr, C0 < Ctr → Trans M Hm Ctr)
    (sup : (K →+* ℂ) → V → ℝ) (hsup : ∀ σ f, f ≠ 0 → 0 < sup σ f) (tableDegreeThreeBase ka Pd : ℝ)
    (hLAM : ∀ f ∈ M, f ≠ 0 →
      -(tableDegreeThreeBase * ka) ≤ (∑ σ : K →+* ℂ, Real.log (sup σ f)) / (Fintype.card (K →+* ℂ) : ℝ))
    (hS2 : ∀ σ f, sup σ f ^ 2 ≤ Real.exp Pd * N2 σ f ^ 2)
    (a0 lrw : ℝ) (mx : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → Fin ρ → ℝ)
    (hE : ∀ σ k, ∑ γ ∈ (z k).support, N2 σ (z k γ) ≤ Real.exp (a0 * (lrw + mx σ) + S σ k))
    (ha0 : 0 ≤ a0) (t G Prw PO L F0 ld : ℝ) (ht : 1 ≤ t) (hG0 : 0 ≤ G) (hPrw : 0 ≤ Prw) (hPd : 0 ≤ Pd)
    (hPO : 0 ≤ PO) (hka : 1 ≤ ka) (hF0 : 0 ≤ F0)
    (hLW : (∑ σ, mx σ) / (Fintype.card (K →+* ℂ) : ℝ) ≤ G * L)
    (hL0 : ∀ k, (∑ σ, S σ k) / (Fintype.card (K →+* ℂ) : ℝ) ≤ G * F0)
    (hwt : a0 * L + F0 = ka + a0) (ha : a0 ≤ ka) (hrw : lrw ≤ Prw * (L - 1)) (hd : ld ≤ Pd)
    (hCt : Real.log C0 ≤ t * (ld + Real.log (finrank ℚ K : ℝ)))
    (hn : Real.log (finrank ℚ K : ℝ) ≤ PO)
    (hr : Real.log |((discr K : ℤ) : ℝ)| / (finrank ℚ K : ℝ) ≤ PO) :
    Summable (fun la => c la * lw K la) ∧
      ∑' la, c la * lw K la ≤ ρ * ((2 * G + Prw + tableDegreeThreeBase + (t + 1 / 2) * (Pd + PO)) * ka) := by
  obtain ⟨hS, hb⟩ := log_sup_sum_le_of_nonvanishing_det_limit M z c hc0 hG hW Hm C0 hC0 hT sup hsup (tableDegreeThreeBase * ka) Pd hLAM hS2 a0 lrw mx S hE
    (G * L) (G * F0) ha0 hLW hL0
  have hnpos : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hfun : (fun la => c la * lw K la) = fun la => (c la * lnN la) / (finrank ℚ K : ℝ) := by
    funext la; unfold lw lnN; ring
  rw [hfun]
  refine ⟨hS.div_const _, ?_⟩
  rw [tsum_div_const, div_le_iff₀ hnpos]
  refine hb.trans ?_
  have hsz := deep_size t a0 (G * L) (G * F0) lrw G Prw tableDegreeThreeBase Pd PO L F0 ka ld (Real.log (finrank ℚ K : ℝ))
    (Real.log |((discr K : ℤ) : ℝ)| / (finrank ℚ K : ℝ)) ht ha0 hG0 hPrw hPd hPO hka hF0 le_rfl le_rfl hwt ha hrw hd hn hr
  have hρ : (0 : ℝ) ≤ (ρ : ℝ) := Nat.cast_nonneg _
  have hdisc : Real.log |((discr K : ℤ) : ℝ)| =
      (finrank ℚ K : ℝ) * (Real.log |((discr K : ℤ) : ℝ)| / (finrank ℚ K : ℝ)) := by field_simp
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  rw [hdisc, ← mul_add, mul_comm _ (finrank ℚ K : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hnpos.le
  linarith
end Formalism.MainNotions.Gaps.SizeBoundsAlt
