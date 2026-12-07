-- Prove2me | Theorems.hex_02.hex_dd.Thm_GlobalTheory_T_line_decomposition_unipotent
-- name    : GlobalTheory.T.line_decomposition_unipotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:12:32.474484+00:00
-- url     : https://prove2.me/theorems/02dd63ed-46bd-568e-bbc3-7591d25b2190
-- title:
--   T: line decomposition unipotent
-- statement:
--   The T construction uses the line decomposition unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDecompositionUnipotentStatement.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDecompositionUnipotentStatement.lean#L10-L21

import Mathlib
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotent
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_61.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotentStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.line_decomposition_unipotent : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ γ ∈ Lines σ W, ∃ γu ∈ Lines σ W, ∃ γl ∈ Lines σ W, ∃ γk ∈ Lines σ W, (∀ t, γu t ∈ unip σ W H') ∧
      (∃ (τ : Multiplicative ℝ →* (AE F E)ˣ) (γ₁ : Multiplicative ℝ →* UA σ W₁.J), γ₁ ∈ Lines σ W₁ ∧
        ∀ t, IsLevi H' (τ t) (γ₁ t) (γl t)) ∧ (∀ t, γk t ∈ KInf σ W B.emb) ∧
      ∀ f ∈ M.Pol B.ψ B.emb, ∀ f₁ g₁ g₂ g₃ : SInf F (Fin n × Fin d),
        ActsD (evI F) (fun t => om (1, γ (Multiplicative.ofAdd t))) f f₁ →
        ActsD (evI F) (fun t => om (1, γu (Multiplicative.ofAdd t))) f g₁ →
        ActsD (evI F) (fun t => om (1, γl (Multiplicative.ofAdd t))) f g₂ →
        ActsD (evI F) (fun t => om (1, γk (Multiplicative.ofAdd t))) f g₃ → f₁ = g₁ + g₂ + g₃ := by sorry
