-- Prove2me | Theorems.hex_25.hex_21.Thm_GlobalTheory_ThK_GLTwo_LiftUnip_iff_of_lift
-- name    : GlobalTheory.ThK.GLTwo.LiftUnip.iff_of_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:43.077756+00:00
-- url     : https://prove2.me/theorems/252171a5-1cb6-54b9-a008-d8033fafbf08
-- title:
--   Lift Unip: iff of lift
-- statement:
--   The Lift Unip construction uses the iff of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneFourierExpansion.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneFourierExpansion.lean#L33-L55

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentMono
import Definitions.hex_55.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneFourierExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.GLTwo GlobalTheory.ThK.GLTwo.LiftUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.StdPar
open GlobalTheory.SiegelSet (adMat)

theorem GlobalTheory.ThK.GLTwo.LiftUnip.iff_of_lift {R : Type} [CommRing R] {n n₁ : ℕ} (P Q : Matrix (Fin n) (Fin n) R) (P₁ Q₁ : Matrix (Fin n₁) (Fin n₁) R)
    (x : Fin n → R) (ι : Matrix (Fin n) (Fin n₁) R) (hQP : Q * P = 1) (hPQ₁ : P₁ * Q₁ = 1)
    (hx : P *ᵥ x = x) (hι : ∀ z, ∃ a : R, P *ᵥ (ι *ᵥ z) = a • x + ι *ᵥ (P₁ *ᵥ z))
    (A : Submodule R (Fin n₁ → R)) (hA : ∀ y, y ∈ A ↔ P₁ *ᵥ y ∈ A) (w : Fin n → R) :
    (∃ (c : R) (z : Fin n₁ → R), z ∈ A ∧ w = c • x + ι *ᵥ z) ↔
      ∃ (c : R) (z : Fin n₁ → R), z ∈ A ∧ P *ᵥ w = c • x + ι *ᵥ z := by sorry
