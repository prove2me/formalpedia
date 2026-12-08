-- Prove2me | Theorems.hex_0b.hex_24.Thm_GlobalTheory_T_config_B_local_part_triple
-- name    : GlobalTheory.T.config_B_local_part_triple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:48:27.21638+00:00
-- url     : https://prove2.me/theorems/0b24a77e-b1a7-5ada-8cc2-b11523617dce
-- title:
--   T: config B local part triple
-- statement:
--   The T construction uses the config B local part triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartTripleStatement.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartTripleStatement.lean#L11-L24

import Mathlib
import Definitions.hex_c2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartTriple
import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_7b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartTripleStatement
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_B_local_part_triple : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ μ : Measure (idelesAt E (evI F)), μ.IsHaarMeasure → ∀ l : SInf F (Fin b × Fin (a + b)) →L[ℂ] ℂ,
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ) (h : idelesAt E (evI F) → ℝ), Integrable h μ ∧
      (∀ φ : SInf F (Fin (b + 2) × Fin (a + (b + 2))), AEStronglyMeasurable (fun y : idelesAt E (evI F) =>
        l (((X.ν y.1 : ℂ) * ((absE F E y.1 : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1)) •
          ei' (locOpInf (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' y.1))) φ))) μ) ∧
      ∀ (φ : SInf F (Fin (b + 2) × Fin (a + (b + 2)))) (y : idelesAt E (evI F)),
        ‖l (((X.ν y.1 : ℂ) * ((absE F E y.1 : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1)) •
          ei' (locOpInf (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' y.1))) φ))‖ ≤
        C * (s.sup (schwartzSeminormFamily ℂ (Fin (b + 2) × Fin (a + (b + 2)) → mixedEmbedding.mixedSpace F) ℂ)) φ * h y := by sorry
