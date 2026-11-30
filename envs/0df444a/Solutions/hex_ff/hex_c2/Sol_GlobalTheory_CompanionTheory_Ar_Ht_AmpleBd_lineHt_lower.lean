-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.lineHt_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:12:05.621769+00:00
-- url     : https://prove2.me/submissions/5fa439ce-3c78-47c0-b383-4a933ba3fd12

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
import Definitions.hex_13.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNormStatement
import Definitions.hex_53.hex_25.Def_ReciprocityTheory_SemistableReduction_LogNormCoeffSubLeBlockSphereLogMean
import Definitions.hex_e9.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBounds
import Theorems.hex_a5.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_ptsOver_emb
import Theorems.hex_89.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_hasVal_emb
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_08.hex_50.Thm_GlobalTheory_T_archimedean_value_bound
import Theorems.hex_03.hex_a5.Thm_GlobalTheory_T_height_lower_bound_chart_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
theorem _root_.solution {y : (Σ k, ι k) → Ω} {d : ℕ} (hv : IsArithVar (mCoordIdeal y) d) (hb : Birational y)
    (M : HermLine ι) (hM : IsSmoothHerm M) (u : Ω) (hu : u ∈ chartLatNm y M.a 1) :
    ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ ptsOver L (mCoordIdeal y), ∀ val : L, val ≠ 0 →
      HasVal y M.a u w val → -C ≤ lineHt M L w := by
  have hu' : ((1 : ℕ) : Ω) * u ^ 1 ∈ chartLatNm y M.a 1 := by simpa using hu
  obtain ⟨C, hC⟩ := GlobalTheory.T.archimedean_value_bound K ι Ω y d hv hb M 1 1 u hM one_pos one_pos hu'
  refine ⟨C, fun L _ _ w hw val hval hw' => ?_⟩
  have h1 := GlobalTheory.T.height_lower_bound_chart_norm K ι Ω y d hv hb M.a u 1 1 one_pos one_pos hu' (fun z => Real.log (M.h z)) L w hw val hval hw'
  simp only [Nat.cast_one, Real.log_one, div_one, sub_zero] at h1
  refine le_trans ?_ h1
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hc : ∑ _σ : L →+* ℂ, (-C) = Module.finrank ℚ L * (-C) := by
    simp [Finset.card_univ, Embeddings.card L ℂ]
  rw [le_inv_mul_iff₀ hd, ← hc]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hz := ptsOver_emb σ hw
  have h2 := hC _ hz (σ val) (hasVal_emb σ hw')
  have hvp : 0 < ‖σ val‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hval)
  have hpos := M.pos (fun p => σ (w p)) hz.1
  have h3 := Real.log_le_log hvp h2
  rw [Real.log_mul (Real.exp_pos C).ne' hpos.ne', Real.log_exp] at h3
  linarith
end GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
