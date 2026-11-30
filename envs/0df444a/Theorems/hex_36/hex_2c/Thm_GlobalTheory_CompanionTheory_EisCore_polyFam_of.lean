-- Prove2me | Theorems.hex_36.hex_2c.Thm_GlobalTheory_CompanionTheory_EisCore_polyFam_of
-- name    : GlobalTheory.CompanionTheory.EisCore.polyFam_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:12:20.888179+00:00
-- url     : https://prove2.me/theorems/362c616d-165d-5a6b-86a9-84790e8a939c
-- title:
--   Eis Core: poly Fam of
-- statement:
--   The Eis Core construction uses the poly Fam of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean#L90-L97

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
variable {G : Type} [Group G] [TopologicalSpace G] {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EisCore.polyFam_of {π : G →* GL ι 𝔸[k]} (hπ : Continuous π) {Ψ : (ι → 𝔸[k]) → ℂ} {ω : HeckeCharacter k}
    {F : ℂ → GL ι 𝔸[k] → ℂ} (h : IsEpCont Ψ ω F) (D : GL ι 𝔸[k]) :
    PolyFam fun z g => F z (π g * D) := by sorry
