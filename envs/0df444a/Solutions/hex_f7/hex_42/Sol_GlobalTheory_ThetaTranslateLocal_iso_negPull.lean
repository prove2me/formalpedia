-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.iso_negPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:02:43.596159+00:00
-- url     : https://prove2.me/submissions/0a1803c6-d11e-4474-a024-ffc2587e41f0

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
import Theorems.hex_3e.hex_ff.Thm_GlobalTheory_ThetaTranslateLocal_mem_cov
import Theorems.hex_cd.hex_0a.Thm_GlobalTheory_ThetaTranslateLocal_mulN_neg_one_transl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaTranslateLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.ThetaTranslateLocal
theorem _root_.solution {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    {j j' : Fl g → Pt E g → ℂ} {φ : Pt E g → ℂ}
    (h : IsBundleIso U τ (stdLat g) j j' φ) :
    IsBundleIso U τ (stdLat g) (mulPullFactor (-1) j) (mulPullFactor (-1) j')
      (fun P => φ (mulN (-1) P)) := by
  have hm : ∀ P ∈ cov U g, mulN (-1) P ∈ cov U g := fun P hP => mem_cov.2 (mem_cov.1 hP)
  refine ⟨?_, fun P hP => h.2.1 _ (hm P hP), fun l hl P hP => ?_⟩
  · have hd : Differentiable ℂ (mulN (E := E) (g := g) (-1)) := by
      unfold mulN; fun_prop
    exact h.1.comp hd.differentiableOn hm
  · simp only [mulPullFactor]
    rw [mulN_neg_one_transl]
    exact h.2.2 _ (Submodule.smul_mem _ _ hl) _ (hm P hP)
end GlobalTheory.ThetaTranslateLocal
