-- Prove2me | Theorems.hex_26.hex_ac.Thm_GlobalTheory_ThK_RealLineGrowthDerivative_foldr_lineDer_comp
-- name    : GlobalTheory.ThK.RealLineGrowthDerivative.foldr_lineDer_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:57.094962+00:00
-- url     : https://prove2.me/theorems/26ac7e49-86e2-5f41-b33b-ae4efe0ce3e4
-- title:
--   Real Line Growth Derivative: foldr line Der comp
-- statement:
--   The Real Line Growth Derivative construction uses the foldr line Der comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtFoldrLineDer.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtFoldrLineDer.lean#L43-L51

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealLineGrowthDerivative
open GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem GlobalTheory.ThK.RealLineGrowthDerivative.foldr_lineDer_comp {K₀ K₁ : Matrix (Fin n) (Fin n) E} (e : GAd σ K₀ ≃* GAd σ K₁) (f : GAd σ K₁ → ℂ) :
    ∀ l : List (ℝ → GAd σ K₀), l.foldr lineDer (fun x => f (e x)) =
      fun x => (l.map fun γ t => e (γ t)).foldr lineDer f (e x) := by sorry
