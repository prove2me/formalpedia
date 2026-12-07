-- Prove2me | Theorems.hex_10.hex_60.Thm_GlobalTheory_T_plane_transform_restriction
-- name    : GlobalTheory.T.plane_transform_restriction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:47:58.161975+00:00
-- url     : https://prove2.me/theorems/106056c1-c1f6-5c03-8473-72c0f3eb2a2c
-- title:
--   T: plane transform restriction
-- statement:
--   The T construction uses the plane transform restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianSetAdditiveSubgroupStatement.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianSetAdditiveSubgroupStatement.lean#L13-L20

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroup
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_c6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroupStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.plane_transform_restriction : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E)
    (n d d₁ r s r' s' i₀ i₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (M : Model σ X W)
    (M₁ : Model σ X W₁), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' → H'.IsAdapted σ B W W₁ i₀ i₁ →
    (0 ∈ lagSet M M₁ H') ∧ (∀ l ∈ lagSet M M₁ H', ∀ l' ∈ lagSet M M₁ H', l + l' ∈ lagSet M M₁ H') ∧
    (∀ t : ℝ, ∀ l ∈ lagSet M M₁ H', t • l ∈ lagSet M M₁ H') ∧
    (∀ l ∈ lagSet M M₁ H', ∀ l' ∈ lagSet M M₁ H', trP F _ l.1 l'.2 = trP F _ l'.1 l.2) ∧
    ∀ v, (∀ l ∈ lagSet M M₁ H', trP F _ v.1 l.2 = trP F _ l.1 v.2) → v ∈ lagSet M M₁ H' := by sorry
