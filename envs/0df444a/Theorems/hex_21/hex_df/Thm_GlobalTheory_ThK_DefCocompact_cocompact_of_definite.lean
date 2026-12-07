-- Prove2me | Theorems.hex_21.hex_df.Thm_GlobalTheory_ThK_DefCocompact_cocompact_of_definite
-- name    : GlobalTheory.ThK.DefCocompact.cocompact_of_definite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:42.71022+00:00
-- url     : https://prove2.me/theorems/21dffd33-4146-55ff-bf65-b3b3ebec0ded
-- title:
--   Def Cocompact: cocompact of definite
-- statement:
--   The Def Cocompact construction uses the cocompact of definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionTheoryAnisotropicCompactQuotient.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionTheoryAnisotropicCompactQuotient.lean#L50-L64

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicDoubleCosetFinite
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
import Definitions.hex_79.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionTheoryAnisotropicCompactQuotient
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DefCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.DefCocompact.cocompact_of_definite : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ →
    (∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' → min r s' = 0 →
      ∃ C : Set (UA σ X.J), IsCompact C ∧ ∀ g, ∃ γ ∈ ratU σ X.J, ∃ c ∈ C, g = γ * c) ∧
    ∀ (d r₁ s₁ : ℕ) (W : Spc F E d), W.IsSkew σ B r₁ s₁ → min r₁ s₁ = 0 → (∀ x, form σ W.J x x = 0 → x = 0) ∧
      ∃ C : Set (UA σ W.J), IsCompact C ∧ ∀ h, ∃ γ ∈ ratU σ W.J, ∃ c ∈ C, h = γ * c := by sorry
