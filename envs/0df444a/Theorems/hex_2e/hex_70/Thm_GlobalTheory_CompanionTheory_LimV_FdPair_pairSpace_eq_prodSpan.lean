-- Prove2me | Theorems.hex_2e.hex_70.Thm_GlobalTheory_CompanionTheory_LimV_FdPair_pairSpace_eq_prodSpan
-- name    : GlobalTheory.CompanionTheory.LimV.FdPair.pairSpace_eq_prodSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:36:46.553723+00:00
-- url     : https://prove2.me/theorems/2e704920-b42d-5617-9882-9b3e060c6fc2
-- title:
--   Fd Pair: pair Space eq prod Span
-- statement:
--   The Fd Pair construction uses the pair Space eq prod Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalPairTyped.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimensionalPairTyped.lean#L14-L22

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInfStatement
import Definitions.hex_6b.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalProdSpanStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_ec.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalPairTyped
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.FdPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.LimV.FdPair.pairSpace_eq_prodSpan (U₁ : Submodule ℂ (Sm E a)) (U₂ : Submodule ℂ (Sm E b)) :
    pairSpace U₁ U₂ = prodSpan (U₁.map (Sm E a).subtype) (U₂.map (Sm E b).subtype) := by sorry
