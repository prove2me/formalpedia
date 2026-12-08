-- Prove2me | Theorems.hex_3c.hex_3d.Thm_GlobalTheory_T_local_stabilizer_levi_decomposition
-- name    : GlobalTheory.T.local_stabilizer_levi_decomposition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:47:49.104161+00:00
-- url     : https://prove2.me/theorems/3c3d5396-5242-527b-8a3b-a37d4bf453e7
-- title:
--   T: local stabilizer levi decomposition
-- statement:
--   The T construction uses the local stabilizer levi decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerLeviDecompositionStatement.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerLeviDecompositionStatement.lean#L13-L20

import Mathlib
import Definitions.hex_49.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLeviDecomposition
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_fd.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLeviDecompositionStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_stabilizer_levi_decomposition : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ →
    W.IsSkew σ B r s → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ v : Pl F,
    ∀ p ∈ UAt σ W (evFin F v), ∀ a : AE F E, mat p *ᵥ incV F H'.x = a • incV F H'.x →
    ∃ (t : (AE F E)ˣ) (h₁ : UA σ W₁.J), (t : AE F E) = a ∧ At (evFin F v) ((t : AE F E) - 1) ∧
      h₁ ∈ UAt σ W₁ (evFin F v) ∧ ∀ z : Fin d₁ → AE F E, ∃ c : AE F E,
        mat p *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ (mat h₁ *ᵥ z) + c • incV F H'.x := by sorry
