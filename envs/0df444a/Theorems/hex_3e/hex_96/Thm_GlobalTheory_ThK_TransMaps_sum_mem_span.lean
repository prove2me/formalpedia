-- Prove2me | Theorems.hex_3e.hex_96.Thm_GlobalTheory_ThK_TransMaps_sum_mem_span
-- name    : GlobalTheory.ThK.TransMaps.sum_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:02:44.802484+00:00
-- url     : https://prove2.me/theorems/3e964a56-f8a1-52d8-bcce-921ef3f97ee4
-- title:
--   Trans Maps: sum mem span
-- statement:
--   The Trans Maps construction uses the sum mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedDiffsInvariantSubspace.lean#L51-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedDiffsInvariantSubspace.lean#L51-L120

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferencesSpanIntertwinersStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_8d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherFurther
import Definitions.hex_c6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDiffsInvariantSubspace
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TransMaps
variable {P V ι : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ThK.TransMaps.sum_mem_span (R : ι → P → P → Prop) (ρ : ι → V →ₗ[ℂ] V) (tot : ∀ y ξ, ∃ ξ₁, R y ξ ξ₁)
    (irred : ∀ Q : Submodule ℂ P, (∀ y ξ ξ₁, R y ξ ξ₁ → ξ ∈ Q → ξ₁ ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (N : Submodule ℂ V) (hN : ∀ y, ∀ x ∈ N, ρ y x ∈ N) {m : ℕ} (T : Fin m → P →ₗ[ℂ] V)
    (hT : ∀ j y ξ ξ₁, R y ξ ξ₁ → T j ξ₁ = ρ y (T j ξ)) (ξ : Fin m → P) (hx : ∑ j, T j (ξ j) ∈ N) :
    ∑ j, T j (ξ j) ∈ Submodule.span ℂ {x | ∃ S : P →ₗ[ℂ] V, (∀ ζ, S ζ ∈ N) ∧
      (∀ y ζ ζ₁, R y ζ ζ₁ → S ζ₁ = ρ y (S ζ)) ∧ ∃ ζ, x = S ζ} := by sorry
