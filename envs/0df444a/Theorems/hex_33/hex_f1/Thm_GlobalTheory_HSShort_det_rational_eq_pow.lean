-- Prove2me | Theorems.hex_33.hex_f1.Thm_GlobalTheory_HSShort_det_rational_eq_pow
-- name    : GlobalTheory.HSShort.det_rational_eq_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:01:14.060829+00:00
-- url     : https://prove2.me/theorems/33f116ab-c987-5024-bbc2-b3f40c4ff673
-- title:
--   HSShort: det rational eq pow
-- statement:
--   The HSShort construction uses the det rational eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetRationalSectionsEqPowProductLinearForms.lean#L33-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetRationalSectionsEqPowProductLinearForms.lean#L33-L150

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDeepestFiltrationStepEqRationalStatement
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMultiplicationFlatColumnsEvalStatement
import Definitions.hex_47.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingMapDetFiltrationWithSymbolsStatement
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCountsDegreeAndWeightedSumStatement
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymbolsOfEvaluatedColumnsHermitianMultSystemStatement
import Definitions.hex_7c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetRationalSectionsEqPowProductLinearForms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSShort

theorem GlobalTheory.HSShort.det_rational_eq_pow : ∀ (F A : Type) [Field F] [NumberField F] [AddCommGroup A] [Module F A] [Module (𝓞 F) A] [IsScalarTower (𝓞 F) F A] (S : Sys F A), S.Hyp → ∀ (E A' : Type) [Field E] [Algebra F E] [AddCommGroup A'] [Module E A'] (s : Fin S.D → Fin S.N → F) (δ : ℕ) (Φ : S.Flat E A' (fun i k => algebraMap F E (s i k)) δ) (d : ℕ) (b : Module.Basis (Fin d) F (S.V S.T)) (c : Fin d → A →ₗ[F] F), S.IsCo b c → ∀ (col : Fin d → S.Col) (m : Fin δ → S.V 0) (ix : (Σ a : Fin (S.T - S.D), MonoDeg (Fin S.D) a) × Fin δ ↪ Fin d), S.Shape δ col m ix → S.deepRank s ≤ (Finset.univ.filter fun k => (col k).j = S.D).card → ∃ γ : E, ∀ l : Fin S.N → E, aeval (join (fun i k => algebraMap F E (s i k)) l) (S.det c col) = γ * (∏ p, ∑ k, l k * Φ.y p k) ^ S.expo := by sorry
