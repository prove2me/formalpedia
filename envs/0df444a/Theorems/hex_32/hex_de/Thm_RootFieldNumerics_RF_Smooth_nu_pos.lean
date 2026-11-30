-- Prove2me | Theorems.hex_32.hex_de.Thm_RootFieldNumerics_RF_Smooth_nu_pos
-- name    : RootFieldNumerics.RF.Smooth.nu_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:45:46.491721+00:00
-- url     : https://prove2.me/theorems/32deb5ec-b2eb-41cb-81a7-f78fc5d8fbf0
-- title:
--   Smooth: nu pos
-- statement:
--   The Smooth construction uses the nu pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsUnitMetric.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsUnitMetric.lean#L88-L91

import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
open RootFieldNumerics RootFieldNumerics.RF RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem RootFieldNumerics.RF.Smooth.nu_pos {f : MRing J} (d : K → ℕ) {w : (Σ k, J k) → ℂ} (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) (h : evC w f ≠ 0) :
    0 < nu f d w := by sorry
