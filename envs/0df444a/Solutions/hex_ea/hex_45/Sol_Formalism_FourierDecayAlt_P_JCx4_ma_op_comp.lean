-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.ma_op_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:44:55.275044+00:00
-- url     : https://prove2.me/submissions/9544210b-51b1-4a72-8ef9-e43c2f371ae8

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_34.hex_4d.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_inCC
import Theorems.hex_51.hex_3b.Thm_Formalism_FourierDecayAlt_P_JCx4_ma_inCC_lin
import Theorems.hex_e4.hex_29.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Wp Wq}
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution {d₁ o₁ d₂ o₂ d o : ℕ} (hd : d₁ + d₂ ≤ d) (ho : o₁ + o₂ ≤ o)
    {Θ₁ Θ₂ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)} (h₁ : maOp Wp Wq d₁ o₁ Θ₁)
    (h₂ : maOp Wp Wq d₂ o₂ Θ₂) : maOp Wp Wq d o (fun F => Θ₁ (Θ₂ F)) := by
  have hdr : (d₁ : ℝ) + d₂ ≤ d := by exact_mod_cast hd
  have hin : ∀ (A : ℝ) (m : ℕ) (F : Mat k r → (Wq →L[ℂ] Wp)), InCC (A + d) (m + o) F →
      InCC (A + d₁ + d₂) (m + o₁ + o₂) F := fun A m F ⟨b, hb⟩ =>
    ⟨b, pd_ccle_mono (by linarith) (by omega) hb⟩
  refine ⟨fun A m => ?_, fun A m F F' c hF hF' g hg => ?_, fun A m F F' hF hF' hE g hg => ?_⟩
  · obtain ⟨K₁, hK₁0, hK₁⟩ := h₁.1 A m
    obtain ⟨K₂, hK₂0, hK₂⟩ := h₂.1 (A + d₁) (m + o₁)
    refine ⟨K₁ * K₂, mul_nonneg hK₁0 hK₂0, fun F b hF => ?_⟩
    rw [mul_assoc]
    exact hK₁ _ _ (hK₂ F b (pd_ccle_mono (by linarith) (by omega) hF))
  · have h2F : InCC (A + d₁) (m + o₁) (Θ₂ F) := ma_inCC h₂ (hin A m F hF)
    have h2F' : InCC (A + d₁) (m + o₁) (Θ₂ F') := ma_inCC h₂ (hin A m F' hF')
    have h2s : InCC (A + d₁) (m + o₁) (Θ₂ (F + c • F')) :=
      ma_inCC h₂ (hin A m _ (ma_inCC_lin c hF hF'))
    have hE : ∀ g ∈ GV k r, Θ₂ (F + c • F') g = (Θ₂ F + c • Θ₂ F') g := fun g hg =>
      h₂.2.1 (A + d₁) (m + o₁) F F' c (hin A m F hF) (hin A m F' hF') g hg
    show Θ₁ (Θ₂ (F + c • F')) g = Θ₁ (Θ₂ F) g + c • Θ₁ (Θ₂ F') g
    rw [h₁.2.2 A m _ _ h2s (ma_inCC_lin c h2F h2F') hE g hg]
    exact h₁.2.1 A m _ _ c h2F h2F' g hg
  · have h2F : InCC (A + d₁) (m + o₁) (Θ₂ F) := ma_inCC h₂ (hin A m F hF)
    have h2F' : InCC (A + d₁) (m + o₁) (Θ₂ F') := ma_inCC h₂ (hin A m F' hF')
    exact h₁.2.2 A m _ _ h2F h2F'
      (fun g hg => h₂.2.2 (A + d₁) (m + o₁) F F' (hin A m F hF) (hin A m F' hF') hE g hg) g hg
end Formalism.FourierDecayAlt.P.JCx4
