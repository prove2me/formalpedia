-- Prove2me | solution 1 for LevelTowerAlt.MuBd.quot_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:06.611124+00:00
-- url     : https://prove2.me/submissions/ccc97f75-cf01-465a-a530-d072d0841c75

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Theorems.hex_80.hex_d9.Thm_LevelTowerAlt_MuBd_norm_entry_le
import Theorems.hex_19.hex_ad.Thm_LevelTowerAlt_MuBd_quotNormSq_le
import Theorems.hex_98.hex_fb.Thm_P2M_LevelTowerAlt_MuBd_submatrix_gram__d816a857a757
import Theorems.hex_29.hex_23.Thm_LevelTowerAlt_MuBd_Gr_clm
import Theorems.hex_4d.hex_5d.Thm_LevelTowerAlt_MuBd_Gr_of_contDiffAt
import Theorems.hex_ac.hex_d0.Thm_LevelTowerAlt_MuBd_Gr_sandwich
import Theorems.hex_20.hex_31.Thm_LevelTowerAlt_MuBd_det_lower
import Theorems.hex_0e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_loewner_inv_2ecffa77a8a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {l : Filter V} {L E : V → ℝ}
local notation "𝟙" => (fun _ => (1 : ℝ))
namespace LevelTowerAlt.MuBd
theorem _root_.solution {j N : ℕ} (hj : j ≤ N) (hN : 0 < N) {t₀ : V} (hl : l ≤ 𝓝 t₀) {R : V → ℝ}
    (hR : ∀ᶠ t in l, Real.exp 1 ≤ R t) (hE : 𝟙 =O[l] E)
    {S : V → Matrix (Fin N) (Fin N) ℂ} (hS : ∀ p q, ContDiffAt ℝ 1 (fun t => S t p q) t₀)
    (h0 : Function.Injective (S t₀).mulVec)
    {H : V → Matrix (Fin N) (Fin N) ℂ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hH : ∀ᶠ t in l, (H t).PosDef ∧ ((H t)⁻¹ - (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef ∧
      (((C * R t : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - (H t)⁻¹).PosSemidef)
    (hd : ∀ p q, ∀ᶠ t in l, DifferentiableAt ℝ (fun s => H s p q) t)
    (hD : ∀ p q, fderiv ℝ (fun s => H s p q) =O[l] E)
    (hG : ∀ᶠ t in l, ((S t)ᴴ * H t * S t).PosDef) :
    Gr l (fun t => Real.log (R t)) (fun t => R t ^ N * E t) (fun t =>
      (Real.log ((S t)ᴴ * H t * S t).det.re -
        Real.log (((S t)ᴴ * H t * S t).submatrix (headIdx hj) (headIdx hj)).det.re) / 2) ∧
    ∃ B : ℝ, ∀ᶠ t in l, quotNormSq hj ((S t)ᴴ * H t * S t) ≤ B := by
  have hSg : ∀ p q, Gr l 𝟙 E fun t => S t p q := fun p q => Gr.of_contDiffAt hl (isBigO_refl _ _) hE (hS p q)
  have hHg : ∀ p q, Gr l 𝟙 E fun t => H t p q := fun p q => ⟨hd p q, IsBigO.of_bound c⁻¹ (hH.mono fun t h => by
    rw [norm_one, mul_one]
    exact norm_entry_le h.1.posSemidef (GramDetSandwich.loewner_inv hN _ _ _ hc h.1 h.2.1 h.2.2).2.2 p q), hD p q⟩
  have hGg := Gr.sandwich hSg hHg
  have hSc : ContinuousAt S t₀ := continuousAt_pi.2 fun p => continuousAt_pi.2 fun q => (hS p q).continuousAt
  have hPD : ((S t₀)ᴴ * 1 * S t₀).PosDef := Matrix.PosDef.one.conjTranspose_mul_mul_same h0
  obtain ⟨c1, hc1, h1⟩ := det_lower le_rfl hl hR hSc hPD hc hC hH
  obtain ⟨c2, hc2, h2⟩ := det_lower hj hl hR (A := fun t => (S t).submatrix id (headIdx hj))
    ((continuous_id.matrix_submatrix _ _).continuousAt.comp hSc)
    (by rw [← submatrix_gram']; exact hPD.submatrix (Fin.castLE_injective hj)) hc hC hH
  simp only [← submatrix_gram'] at h2
  have g1 := (Gr.clm Complex.reCLM (Gr.det hGg)).log hR hc1 h1
  have g2 := (Gr.clm Complex.reCLM (Gr.det (M := fun t => ((S t)ᴴ * H t * S t).submatrix (headIdx hj) (headIdx hj))
    fun p q => hGg _ _)).log hR hc2 h2
  refine ⟨?_, ?_⟩
  · have := (Gr.clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) g1).add
      (Gr.clm ((-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) g2)
    convert this using 2 with t
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.reCLM_apply]
    ring
  · obtain ⟨B, hB⟩ := (Gr.det (M := fun t => ((S t)ᴴ * H t * S t).submatrix (tailIdx hj) (tailIdx hj))
      fun p q => hGg _ _).bdd.bound
    refine ⟨B, ?_⟩
    filter_upwards [hB, hG] with t h1 h2
    rw [norm_one, mul_one] at h1
    exact (quotNormSq_le hj h2).trans ((Complex.re_le_norm _).trans h1)
end LevelTowerAlt.MuBd
