-- Prove2me | Theorems.hex_22.hex_48.Thm_GlobalTheory_FlagZ_WeightDrop_isSelfInter_wtLine_zero
-- name    : GlobalTheory.FlagZ.WeightDrop.isSelfInter_wtLine_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:19:32.481694+00:00
-- url     : https://prove2.me/theorems/2248f69b-082b-5d6a-ab1c-3f147d448bc1
-- title:
--   Weight Drop: is Self Inter wt Line zero
-- statement:
--   The Weight Drop construction uses the is Self Inter wt Line zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineSelfIntersectionZeroOfEqual.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineSelfIntersectionZeroOfEqual.lean#L16-L27

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
import Definitions.hex_90.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineSelfIntersectionZeroOfEqual
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB GlobalTheory.CovTop
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WeightDrop

theorem GlobalTheory.FlagZ.WeightDrop.isSelfInter_wtLine_zero : Hypotheses2 → ∀ (ι : Type) [Fintype ι] (N : ℕ)
    (lam : ι → Fin N → ℤ) (j : ℕ) (τ : ι), 1 ≤ j → j < N →
    (∀ a b : Fin N, (b : ℕ) = a + 1 → (b : ℕ) = j → lam τ a = lam τ b) → (wtLine lam).IsSelfInter 0 := by sorry
