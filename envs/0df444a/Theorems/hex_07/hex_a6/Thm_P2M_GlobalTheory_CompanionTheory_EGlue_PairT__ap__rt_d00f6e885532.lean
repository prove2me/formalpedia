-- Prove2me | Theorems.hex_07.hex_a6.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__rt_d00f6e885532
-- name    : P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__rt_d00f6e885532
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:56:01.719063+00:00
-- url     : https://prove2.me/theorems/07a64c20-6d60-5eea-bc03-ff56cf16a83d
-- title:
--   P2 M Global Theory Companion Theory EGlue Pair T  ap  rt d00f6e885532: P2 M Global Theory Companion Theory EGlue Pair T  ap  rt d00f6e885532
-- statement:
--   The P2 M Global Theory Companion Theory EGlue Pair T  ap  rt d00f6e885532 construction uses the P2 M Global Theory Companion Theory EGlue Pair T  ap  rt d00f6e885532 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSecondStep.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairSecondStep.lean#L69-L78

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpan
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
import Definitions.hex_23.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSecondStep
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
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.PairT₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)} {F G : H E a b → ℂ}

theorem P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__rt_d00f6e885532 (hS : PairSlices) (T : Sm E b →ₗ[ℂ] Sm E b)
    (hT : ∀ o, ∀ ψ ∈ U₂, T (act o ψ) = act o (T ψ)) (hF : F ∈ pairSpace U₁ U₂) (g : Hf E a b)
    (x : H E a b) : ap₂ T (fun y => F (y * finH g)) x = ap₂ T F (x * finH g) := by sorry

alias «GlobalTheory».«CompanionTheory».«EGlue».«PairT₂».«ap₂_rt» := P2M_GlobalTheory_CompanionTheory_EGlue_PairT__ap__rt_d00f6e885532
