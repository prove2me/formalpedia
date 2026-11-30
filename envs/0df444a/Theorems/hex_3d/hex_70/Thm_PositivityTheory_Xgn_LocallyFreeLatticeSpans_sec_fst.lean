-- Prove2me | Theorems.hex_3d.hex_70.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_sec_fst
-- name    : PositivityTheory.Xgn.LocallyFreeLatticeSpans.sec_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:44:30.476152+00:00
-- url     : https://prove2.me/theorems/3d70074c-295d-5e91-9663-0745da6cffce
-- title:
--   Locally Free Lattice Spans: sec fst
-- statement:
--   The Locally Free Lattice Spans construction uses the sec fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharacterDataBaseChange.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CharacterDataBaseChange.lean#L69-L81

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {V Z : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Z] [Module Ω Z]

theorem PositivityTheory.Xgn.LocallyFreeLatticeSpans.sec_fst (Δ : AddSubgroup (V × Z)) (hΔ : ∀ a ∈ R, ∀ v ∈ Δ, a • v ∈ Δ) (π : V →ₗ[Ω] V)
    {N : ℕ} (L : AddSubgroup V) (hL : LocFree R N L) (h : ∀ v ∈ L, ∃ z, (π v, z) ∈ Δ)
    (h' : ∀ v z, (v, z) ∈ Δ → v ∈ L ∧ π v = v) :
    ∃ σ : V →ₗ[Ω] Z, ∀ v z, (v, z) ∈ Δ → (v, σ v) ∈ Δ := by sorry
