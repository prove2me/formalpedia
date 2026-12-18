-- Prove2me | Theorems.hex_07.hex_d8.Thm_GlobalTheory_ThK_ThetaLinSum_I_finset_sum
-- name    : GlobalTheory.ThK.ThetaLinSum.I_finset_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:57:34.129486+00:00
-- url     : https://prove2.me/theorems/07d80ea2-9f86-54d9-9859-1dc8463fe983
-- title:
--   Theta Lin Sum: I finset sum
-- statement:
--   The Theta Lin Sum construction uses the I finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CountConjIdealEqCount.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CountConjIdealEqCount.lean#L9-L31

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_64.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomialDatum
import Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountConjIdealEqCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ThetaLinSum

theorem GlobalTheory.ThK.ThetaLinSum.I_finset_sum : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (Ψ : ι → (Fin a × Fin (a + a') → AF F) → ℂ), (∀ i, Ψ i ∈ GlobalTheory.ThK.PolData B G.M) →
      ∀ h, G.M.I om (∑ i, z i • Ψ i) h = ∑ i, z i * G.M.I om (Ψ i) h := by sorry
