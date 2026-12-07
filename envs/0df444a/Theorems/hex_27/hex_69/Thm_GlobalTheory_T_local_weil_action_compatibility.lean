-- Prove2me | Theorems.hex_27.hex_69.Thm_GlobalTheory_T_local_weil_action_compatibility
-- name    : GlobalTheory.T.local_weil_action_compatibility
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:05:16.34874+00:00
-- url     : https://prove2.me/theorems/27697323-dbf2-5326-9bb0-a06dde3c28bc
-- title:
--   T: local weil action compatibility
-- statement:
--   The T construction uses the local weil action compatibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilActionCompatibilityStatement.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilActionCompatibilityStatement.lean#L11-L17

import Mathlib
import Definitions.hex_2c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibility
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_weil_action_compatibility : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ)
    (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ (v : Pl F) (g : UA σ X.J) (h : UA σ W.J), g ∈ UAt σ X (evFin F v) →
    h ∈ UAt σ W (evFin F v) → ∀ (w : Matrix (Fin n) (Fin d) (AE F E)), ∀ φ ∈ SB (Fin n × Fin d → Fv F v),
      locOp v (om (g, h)) (locOp v (M.co.rho B.ψ (partFin v w)) φ) =
        locOp v (M.co.rho B.ψ (partFin v (mat g * w * (mat h)ᵀ))) (locOp v (om (g, h)) φ) := by sorry
