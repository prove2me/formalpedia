-- Prove2me | Theorems.hex_35.hex_76.Thm_GlobalTheory_CompanionTheory_EisCore_polyEnt_mul_modPow
-- name    : GlobalTheory.CompanionTheory.EisCore.polyEnt_mul_modPow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:12:23.384546+00:00
-- url     : https://prove2.me/theorems/357652dd-afcc-5fe7-a988-dfe24b020e05
-- title:
--   Eis Core: poly Ent mul mod Pow
-- statement:
--   The Eis Core construction uses the poly Ent mul mod Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L73-L82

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

theorem GlobalTheory.CompanionTheory.EisCore.polyEnt_mul_modPow (u : ℂ) (x : IdeleGroup k) {a : ℂ → ℂ} (ha : PolyEnt a) :
    PolyEnt fun z => u * modPow x z * a z := by sorry
