-- Prove2me | Theorems.hex_15.hex_1d.Thm_GlobalTheory_CompanionTheory_EisCore_modPow_strip
-- name    : GlobalTheory.CompanionTheory.EisCore.modPow_strip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:40:11.37824+00:00
-- url     : https://prove2.me/theorems/151dc2e6-5b7c-5763-8a4a-f8ea787450c2
-- title:
--   Eis Core: mod Pow strip
-- statement:
--   The Eis Core construction uses the mod Pow strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L58-L71

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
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
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisCore.modPow_strip (x : IdeleGroup k) (b c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, b ≤ z.re → z.re ≤ c → ‖modPow x z‖ ≤ M := by sorry
