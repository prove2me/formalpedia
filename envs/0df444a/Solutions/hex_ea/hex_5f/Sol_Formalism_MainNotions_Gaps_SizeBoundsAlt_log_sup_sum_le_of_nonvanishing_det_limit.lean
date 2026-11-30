-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.log_sup_sum_le_of_nonvanishing_det_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:21:55.849718+00:00
-- url     : https://prove2.me/submissions/95f08609-846b-4c04-8b05-af1cb8817c49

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
import Theorems.hex_8b.hex_bc.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_log_sup_sum_le_of_nonvanishing_det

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
    (sup : (K →+* ℂ) → V → ℝ) (hsup : ∀ σ f, f ≠ 0 → 0 < sup σ f) (A0 Pd : ℝ)
    (hLAM : ∀ f ∈ M, f ≠ 0 → -A0 ≤ (∑ σ : K →+* ℂ, Real.log (sup σ f)) / (Fintype.card (K →+* ℂ) : ℝ))
    (hS2 : ∀ σ f, sup σ f ^ 2 ≤ Real.exp Pd * N2 σ f ^ 2)
    (a0 lrw : ℝ) (mx : (K →+* ℂ) → ℝ) (S : (K →+* ℂ) → Fin ρ → ℝ)
    (hE : ∀ σ k, ∑ γ ∈ (z k).support, N2 σ (z k γ) ≤ Real.exp (a0 * (lrw + mx σ) + S σ k))
    (LamW Lam0 : ℝ) (ha0 : 0 ≤ a0)
    (hLW : (∑ σ, mx σ) / (Fintype.card (K →+* ℂ) : ℝ) ≤ LamW)
    (hL0 : ∀ k, (∑ σ, S σ k) / (Fintype.card (K →+* ℂ) : ℝ) ≤ Lam0) :
    Summable (fun la => c la * lnN la) ∧
      ∑' la, c la * lnN la ≤ ρ * ((finrank ℚ K : ℝ) * (a0 * (LamW + lrw) + Lam0 + (A0 + Pd / 2) +
        (Real.log C0 - Real.log (finrank ℚ K : ℝ) / 2)) + Real.log |((discr K : ℤ) : ℝ)|) := by
  have key : ∀ δ : ℝ, 0 < δ → Summable (fun la => c la * lnN la) ∧
      ∑' la, c la * lnN la ≤ ρ * ((finrank ℚ K : ℝ) * (a0 * (LamW + lrw) + Lam0 + (A0 + Pd / 2) +
        (Real.log C0 + δ - Real.log (finrank ℚ K : ℝ) / 2)) + Real.log |((discr K : ℤ) : ℝ)|) := by
    intro δ hδ
    have h1 : C0 < C0 * Real.exp δ := by
      have : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ
      nlinarith
    have := log_sup_sum_le_of_nonvanishing_det M z c hc0 hG hW Hm (C0 * Real.exp δ) (hC0.trans h1) (hT _ h1) sup hsup A0 Pd hLAM hS2
      a0 lrw mx S hE LamW Lam0 ha0 hLW hL0
    rwa [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  refine ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hn : (0 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hρ : (0 : ℝ) ≤ (ρ : ℝ) := Nat.cast_nonneg _
  have hq : 0 < (ρ : ℝ) * (finrank ℚ K : ℝ) + 1 := by positivity
  have := (key (ε / ((ρ : ℝ) * (finrank ℚ K : ℝ) + 1)) (div_pos hε hq)).2
  refine this.trans ?_
  have h2 : (ρ : ℝ) * (finrank ℚ K : ℝ) * (ε / ((ρ : ℝ) * (finrank ℚ K : ℝ) + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hq]
    nlinarith [mul_nonneg hρ hn]
  nlinarith [h2]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
