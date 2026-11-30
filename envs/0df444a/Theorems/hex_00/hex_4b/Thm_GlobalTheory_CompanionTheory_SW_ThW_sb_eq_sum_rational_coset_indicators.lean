-- Prove2me | Theorems.hex_00.hex_4b.Thm_GlobalTheory_CompanionTheory_SW_ThW_sb_eq_sum_rational_coset_indicators
-- name    : GlobalTheory.CompanionTheory.SW.ThW.sb_eq_sum_rational_coset_indicators
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:38:23.24823+00:00
-- url     : https://prove2.me/theorems/004bb873-1c3b-4e73-8e9f-4588575f3c79
-- title:
--   Th W: sb eq sum rational coset indicators
-- statement:
--   The Th W construction uses the sb eq sum rational coset indicators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchwartzBruhatSpanIndicators.lean#L11-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SchwartzBruhatSpanIndicators.lean#L11-L68

import Mathlib
import Definitions.hex_f7.hex_cd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SumRhoEqTrace
import Definitions.hex_bb.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompactSubgroupAndLevel
import Definitions.hex_54.hex_9f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SbEqSumCosetIndicators
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_c0.hex_ec.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchwartzBruhatSpanIndicators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.ThW
open scoped ENNReal NNReal MatrixGroups Kronecker
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThW

theorem GlobalTheory.CompanionTheory.SW.ThW.sb_eq_sum_rational_coset_indicators :
    ∀ (F : Type) [Field F] [NumberField F] [MeasurableSpace (A F)] [BorelSpace (A F)] (ι : Type)
      [Fintype ι] [DecidableEq ι] (χ : (ι → A F) → (ι → A F) → ℂ) (μ : Measure (ι → A F)),
      NADual (ι → A F) χ μ → (∀ N : ℕ, 0 < N → IsOpen (latN F ι N : Set (ι → A F))) →
      ∀ φ : (ι → A F) → ℂ, SB φ →
        ∃ N : ℕ, 0 < N ∧ ∃ (s : Finset (ι → F)) (c : (ι → F) → ℂ),
          φ = ∑ a ∈ s, c a • indC N a := by sorry
