-- Prove2me | solution 1 for GlobalTheory.BesselNorm.normSq_eq_betaInf_of_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:08:33.008991+00:00
-- url     : https://prove2.me/submissions/585a27b3-4916-4bad-a37f-72372cde3ad2

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_XiExistsOfBesselXiIntegrable
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_d8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqConstMulArchPairing
import Theorems.hex_a9.hex_a4.Thm_GlobalTheory_BesselNorm_beta_self_eq
import Theorems.hex_32.hex_4f.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_mono_m
import Theorems.hex_f0.hex_49.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_InCC_mono
import Theorems.hex_d5.hex_9f.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_sInCC_mono
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_b7.hex_85.Thm_Formalism_FourierDecayAlt_P_lemma_b_from_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselNorm
namespace GlobalTheory.BesselNorm
theorem _root_.solution : B.XiExists → ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq), ∃ c : ℝ, 0 < c ∧ ∀ (A : ℝ) (F : Mx k r → (Wq →L[ℂ] Wp)), B.AB k r ≤ A → B.InCC A 5 F → B.normSq D F = ENNReal.ofReal (c * B.betaInf D F F).re := by
  intro hX k r Wp _ _ _ _ Wq _ _ _ _ D
  obtain ⟨c, hc0, -, hB1, hB2, -⟩ := (P.lemma_b_from_xi hX).2 k r Wp Wq D (B.AB k r) le_rfl
  refine ⟨(c : ℝ), by exact_mod_cast hc0, fun A F hA hF => ?_⟩
  have hF0 : B.InCC (B.AB k r) 5 F := P.BetaSesquilinearity.sInCC_mono hA le_rfl hF
  obtain ⟨c0, hc0F⟩ := id hF0
  obtain ⟨C, hC⟩ := hB1
  have h4 := P.BetaSesquilinearity.CCle_mono_m (show 4 ≤ 5 by norm_num) hc0F
  have hfin : B.normSq D F ≠ ⊤ := (hC F F c0 c0 hF0 hF0 h4 h4).1
  have hβ := hB2 F F hF0 hF0
  have h1 := beta_self_eq D F (P.BetaSesquilinearity.InCC_mono (show 4 ≤ 5 by norm_num) hF0)
  have hre : (B.normSq D F).toReal = (B.beta D F F).re := by
    rw [h1, Complex.ofReal_re]
  rw [← ENNReal.ofReal_toReal hfin, hre, hβ]
end GlobalTheory.BesselNorm
