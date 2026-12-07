-- Prove2me | Theorems.hex_32.hex_31.Thm_GlobalTheory_T_hyperbolic_decomp_continuous
-- name    : GlobalTheory.T.hyperbolic_decomp_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:55:17.981911+00:00
-- url     : https://prove2.me/theorems/32319fd4-e45a-5c50-b5fc-1febd677c141
-- title:
--   T: hyperbolic decomp continuous
-- statement:
--   The T construction uses the hyperbolic decomp continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicDecompContinuousStatement.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicDecompContinuousStatement.lean#L12-L18

import Mathlib
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicDecompContinuous
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicDecompContinuousStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hyperbolic_decomp_continuous : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n n₁ : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (J₁ : Matrix (Fin n₁) (Fin n₁) E) (x y : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E),
    (∀ z : Fin n → AE F E, ∃ (a b : AE F E) (w : Fin n₁ → AE F E), z = a • incV F x + incM F ι *ᵥ w + b • incV F y) →
    ∀ f : (AE F E)ˣ × UA σ J₁ → Matrix (Fin n) (Fin n) (AE F E),
      (∀ p, f p *ᵥ incV F x = (p.1 : AE F E) • incV F x ∧ f p *ᵥ incV F y = cA σ ((p.1⁻¹ : (AE F E)ˣ) : AE F E) • incV F y ∧
        f p * incM F ι = incM F ι * mat p.2) → Continuous f := by sorry
