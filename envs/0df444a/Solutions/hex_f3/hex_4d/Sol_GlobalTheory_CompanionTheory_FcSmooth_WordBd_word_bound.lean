-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcSmooth.WordBd.word_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:08:49.880949+00:00
-- url     : https://prove2.me/submissions/72330858-2070-4303-b233-0334fbddb885

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBound
import Definitions.hex_54.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordLaplacianPowerBound
import Theorems.hex_df.hex_3a.Thm_GlobalTheory_CompanionTheory_FcSmooth_WordBd_X_skew
import Theorems.hex_6f.hex_c5.Thm_GlobalTheory_CompanionTheory_FcSmooth_WordBd_X_bracket
import Theorems.hex_77.hex_e9.Thm_GlobalTheory_CompanionTheory_FcSmooth_WordBd_word_apply
import Theorems.hex_76.hex_db.Thm_GlobalTheory_CompanionTheory_FcSmooth_WordBd_pow_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_b9.Thm_GlobalTheory_CompanionTheory_CurveJ_sob_comb
import Theorems.hex_b9.hex_1d.Thm_GlobalTheory_CompanionTheory_FcCalc_Ibp_exists_coeff
import Theorems.hex_6b.hex_ab.Thm_GlobalTheory_CompanionTheory_SecBd_cls_congr
import Theorems.hex_32.hex_83.Thm_GlobalTheory_CompanionTheory_SecBd_cls_eq
import Theorems.hex_b7.hex_46.Thm_GlobalTheory_CompanionTheory_SecBd_cls_sub
import Theorems.hex_f7.hex_dc.Thm_GlobalTheory_CompanionTheory_SecBd_cls_sum
import Theorems.hex_5d.hex_ed.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_bs
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_congr
import Theorems.hex_b7.hex_6b.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_smul
import Theorems.hex_50.hex_de.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcSmooth GlobalTheory.CompanionTheory.FcSmooth.WordBd
open GlobalTheory.CompanionTheory.CurveJ (sob_comb)
open GlobalTheory.CompanionTheory.SobOpsPf (sob_bs sob_congr sob_smul sob_sum)
open GlobalTheory.CompanionTheory.SecBd (cls_sum cls_congr cls_eq cls_sub)
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.FcSmooth.WordBd
theorem _root_.solution : ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
    LgFacts → Unimod → RCalc → AlgEst → ClsFacts → IbpSob →
    ∀ w : List (Bool × Fin n × Fin n), ∃ C : ℝ, ∀ f : Mat n → V, Sob μ f →
      ‖cls μ (Rw w f)‖ ≤ C * ∑ j ∈ range (w.length + 1), ‖cls μ (GlobalTheory.CompanionTheory.FcSmooth.Lap^[j] f)‖ := by
  intro n _ _ μ _ V _ _ _ hL hU hR hA hC hI w
  have hu : Uniq μ V := fun f f' hf hf' e g hg =>
    (hC n μ V hU).1 f f' hf.1.continuousOn hf'.1.continuousOn (hf.2 []) (hf'.2 []) e g hg
  choose c hc using fun ij : (Bool × Fin n × Fin n) × (Bool × Fin n × Fin n) =>
    GlobalTheory.CompanionTheory.FcCalc.Ibp.exists_coeff (bs ij.1 * bs ij.2 - bs ij.2 * bs ij.1)
  obtain ⟨C, hCb⟩ := hA (Msob μ V) (Bool × Fin n × Fin n) (X hu) (fun i j k => c (i, j) k)
    (X_skew hu fun f f' hf hf' Y => hI n μ V hL hU hR f f' hf hf' Y)
    (fun i j => X_bracket hu (fun f hf Y Z g hg => ((hR n).1 V f hf.1).2.1 Y Z g hg) i j _ (hc (i, j))) w
  refine ⟨C, fun f hf => ?_⟩
  have h := hCb ⟨cls μ f, cls_mem hf⟩
  have e1 : ‖cls μ (Rw w f)‖ = ‖(w.map (X hu)).prod ⟨cls μ f, cls_mem hf⟩‖ := by
    rw [← word_apply hu w hf]; rfl
  rw [e1]
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_apply hu j hf]
  rfl
end GlobalTheory.CompanionTheory.FcSmooth.WordBd
