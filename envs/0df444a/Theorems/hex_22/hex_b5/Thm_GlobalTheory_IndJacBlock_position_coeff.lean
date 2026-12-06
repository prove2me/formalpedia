-- Prove2me | Theorems.hex_22.hex_b5.Thm_GlobalTheory_IndJacBlock_position_coeff
-- name    : GlobalTheory.IndJacBlock.position_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:04:25.822915+00:00
-- url     : https://prove2.me/theorems/22b53d67-c7e9-586a-8d54-fb369c3e2427
-- title:
--   Ind Jac Block: position coeff
-- statement:
--   The Ind Jac Block construction uses the position coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentInvariantFunctionalInduced.lean#L28-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentInvariantFunctionalInduced.lean#L28-L118

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_83.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDistinctCharactersSplitStatement
import Definitions.hex_57.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPairInducedFiltrationStatement
import Definitions.hex_0f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlotCharactersDistinctStatement
import Definitions.hex_aa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedDetTwistPairCharacterStatement
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpaceStatement
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalThreeBlockStandardStatement
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLeviEmbeddingModularCharacterStatement
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalInduced
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.IndJacBlock
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.FullRankCoinv.IndTwist
set_option maxHeartbeats 1000000

theorem GlobalTheory.IndJacBlock.position_coeff : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (ν : kˣ →* ℂˣ), 1 ≤ n → 2 * n < d → GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν →
  ∀ ℓ : (GL (Fin d) k → ℂ) →ₗ[ℂ] ℂ,
    (∀ u : GL (Fin d) k, GlobalTheory.JacBlock₂.IsUnipStd u → ∀ f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν, ℓ (fun h => f (h * u)) = ℓ f) →
    ∀ f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν, ∃ p q : ℂ, ∀ x : kˣ,
      ℓ (fun h => f (h * GlobalTheory.JacBlock₂.diagFirst x)) = p + q * (((ν x)⁻¹ : ℂˣ) : ℂ) * GlobalTheory.SplitFlip.apow x (((d : ℂ) - 2 * (n : ℂ)) / 2) := by sorry
