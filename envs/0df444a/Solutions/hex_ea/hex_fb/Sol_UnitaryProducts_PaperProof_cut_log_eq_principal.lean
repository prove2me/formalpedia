-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cut_log_eq_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:25:07.553195+00:00
-- url     : https://prove2.me/submissions/389a9967-952b-4d8c-ab9e-3689d8f85b47

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Theorems.hex_77.hex_f9.Thm_UnitaryProducts_Prose_evol_sub_scalar_one
public import Theorems.hex_7a.hex_e1.Thm_UnitaryProducts_Prose_norm_center_lt_pi_of_open_turn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_41.hex_e2.Thm_UnitaryProducts_isStarNormal_evol_one
public import Theorems.hex_c1.hex_05.Thm_UnitaryProducts_spectrum_evol_one_subset_slitPlane
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_70.hex_af.Thm_UnitaryProducts_walkLogIntegral_eq_cfc
public import Theorems.hex_a7.hex_84.Thm_UnitaryProducts_walkLogIntegral_evol
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution {G W : 𝕄} {α : ℝ} (hG : G.IsHermitian)
    (he : evol G 1 = W)
    (hopen : ∀ x ∈ spectrum ℝ G, x ∈ Ioo α (α + 2 * π)) :
    spectrum ℂ (Complex.exp (I * ((α + π : ℝ) : ℂ)) • W) ⊆ Complex.slitPlane ∧
      G = ((α + π : ℝ) : ℂ) • 1 +
        I • cfc Complex.log (Complex.exp (I * ((α + π : ℝ) : ℂ)) • W) := by
  let μ := α + π
  have hn := norm_center_lt_pi_of_open_turn hG (by
    intro i
    exact hopen _ (hG.eigenvalues_mem_spectrum_real i))
  have hcenter : (G - (μ : ℂ) • 1).IsHermitian := by
    apply hG.sub
    change star ((μ : ℂ) • (1 : 𝕄)) = (μ : ℂ) • 1
    simp only [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have hev : evol (G - (μ : ℂ) • 1) 1 = Complex.exp (I * (μ : ℂ)) • W := by
    rw [evol_sub_scalar_one, he]
  have hcut := spectrum_evol_one_subset_slitPlane hcenter hn
  letI := isStarNormal_evol_one hcenter
  have hlog := walkLogIntegral_evol hcenter hn
  rw [walkLogIntegral_eq_cfc _ hcut] at hlog
  constructor
  · simpa only [hev, μ] using hcut
  · rw [← hev, hlog, smul_smul, show I * (-I) = (1 : ℂ) by simp, one_smul]
    dsimp only [μ]
    abel
end UnitaryProducts.PaperProof
