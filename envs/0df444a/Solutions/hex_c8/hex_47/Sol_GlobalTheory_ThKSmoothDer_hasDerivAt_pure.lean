-- Prove2me | solution 1 for GlobalTheory.ThKSmoothDer.hasDerivAt_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:31:36.437581+00:00
-- url     : https://prove2.me/submissions/0baeae53-04ad-45de-ac71-953988096550

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralSmoothAlongRealLines
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_00.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitianStatement
import Definitions.hex_13.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLaplacianPolDataStatement
import Definitions.hex_47.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultLiftDividedPowers
import Theorems.hex_6d.hex_b7.Thm_GlobalTheory_EvZeroInf_pure_eq_tens
import Theorems.hex_5a.hex_c4.Thm_GlobalTheory_ThK_EvUniqInf_rest_pure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
open GlobalTheory GlobalTheory.ThKSmoothDer
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThKSmoothDer
theorem _root_.solution {κ : Type} [Fintype κ] (T : ℝ → Module.End ℂ ((κ → AF F) → ℂ)) {f f₁ : SInf F κ}
    (h : ActsD (evI F) (fun t => T t) f f₁) (φ : (v : Pl F) → (κ → Fv F v) → ℂ)
    (hSB : ∀ v, φ v ∈ GlobalTheory.WeilM.SB (κ → Fv F v))
    (hvac : ∀ᶠ v : Pl F in Filter.cofinite,
      φ v = {x | ∀ (i : κ), x i ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v}.indicator 1)
    (y : κ → AF F) : HasDerivAt (fun t => T t (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) y) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₁ φ y) 0 := by
  rw [GlobalTheory.EvZeroInf.pure_eq_tens, GlobalTheory.EvZeroInf.pure_eq_tens]
  exact h _ (GlobalTheory.ThK.EvUniqInf.rest_pure f φ hSB hvac) y
end GlobalTheory.ThKSmoothDer
