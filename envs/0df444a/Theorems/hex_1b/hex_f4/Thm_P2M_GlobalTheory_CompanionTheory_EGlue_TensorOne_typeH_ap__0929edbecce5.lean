-- Prove2me | Theorems.hex_1b.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_typeH_ap__0929edbecce5
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_typeH_ap__0929edbecce5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:12:38.378587+00:00
-- url     : https://prove2.me/theorems/1bf4f0a2-39e2-551f-aa9d-0531da6dee7c
-- title:
--   P2 M Global Theory Companion Theory EGlue Tensor One type H ap  0929edbecce5: P2 M Global Theory Companion Theory EGlue Tensor One type H ap  0929edbecce5
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Tensor One type H ap  0929edbecce5 construction uses the P2 M Global Theory Companion Theory EGlue Tensor One type H ap  0929edbecce5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L166-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairFirstStep.lean#L166-L190

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_4d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStep
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.TensorOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)}

theorem P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_typeH_ap__0929edbecce5 (hS : PairSlices) {K₁ : Subgroup (GL (Fin a) (Af E))} {K₂ : Subgroup (GL (Fin b) (Af E))}
    {W₁ : Submodule ℂ (Kinf E a → ℂ)} {W₂ : Submodule ℂ (Kinf E b → ℂ)} (hW₁ : FiniteDimensional ℂ W₁)
    (hW₂ : FiniteDimensional ℂ W₂) (T : Sm E a →ₗ[ℂ] Sm E a) (hT : ∀ o, ∀ ψ ∈ U₁, T (act o ψ) = act o (T ψ))
    {F : H E a b → ℂ} (hF : F ∈ pairSpace U₁ U₂) (hty : TypeH K₁ K₂ W₁ W₂ F) : TypeH K₁ K₂ W₁ W₂ (ap₁ T F) := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«TensorOne».«typeH_ap₁» := P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_typeH_ap__0929edbecce5
