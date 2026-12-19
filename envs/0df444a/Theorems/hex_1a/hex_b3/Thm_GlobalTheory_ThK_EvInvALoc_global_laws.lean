-- Prove2me | Theorems.hex_1a.hex_b3.Thm_GlobalTheory_ThK_EvInvALoc_global_laws
-- name    : GlobalTheory.ThK.EvInvALoc.global_laws
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:44:16.332318+00:00
-- url     : https://prove2.me/theorems/1ab373c5-7a09-5d50-a452-d85efc5033b5
-- title:
--   Ev Inv ALoc: global laws
-- statement:
--   The Ev Inv ALoc construction uses the global laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalInvarianceFirstOfHyp.lean#L24-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalInvarianceFirstOfHyp.lean#L24-L115

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFirstVariableStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentModelsStatement
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTensEqOfNeZero
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_28.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfHyp
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvInvALoc

theorem GlobalTheory.ThK.EvInvALoc.global_laws : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    (∀ u ∈ unip σ G.V H, ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')), e (om (u, 1) Ψ) = e Ψ) ∧
    (∀ (g₀ : UA σ G₁.V.J) (g : UA σ G.V.J), IsLevi H 1 g₀ g → ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')),
      e (om (g, 1) Ψ) = om₁ (g₀, 1) (e Ψ)) := by sorry
