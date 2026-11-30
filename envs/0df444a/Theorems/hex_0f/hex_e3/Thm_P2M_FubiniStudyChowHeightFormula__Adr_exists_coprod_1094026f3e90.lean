-- Prove2me | Theorems.hex_0f.hex_e3.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_coprod_1094026f3e90
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_coprod_1094026f3e90
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:34.881733+00:00
-- url     : https://prove2.me/theorems/0fe3d0c0-9951-5c8c-951c-96a39af2b9fb
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists coprod 1094026f3e90: P2 M Fubini Study Chow Height Formula  Adr exists coprod 1094026f3e90
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists coprod 1094026f3e90 construction uses the P2 M Fubini Study Chow Height Formula  Adr exists coprod 1094026f3e90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L313-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L313-L355

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_coprod_1094026f3e90 (U : Chart s) (S : Thick (dp0 R) s) (hS : InN κ S) (h : ⊤ ≤ S.x ⁻¹ᵁ U.1.1) (n : ℕ)
    (hn : 1 ≤ n) : ∃ (P : Thick (dp0 R) s) (i : S ⟶ P) (j : bas s U.1 ⟶ P), InN κ P ∧ IsLev P.δ n ∧
      ∀ (V : Thick (dp0 R) s), IsLev V.δ n → ∀ (φ : S ⟶ V) (b : bas s U.1 ⟶ V),
        ∃! ψ : P ⟶ V, i ≫ ψ = φ ∧ j ≫ ψ = b := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_coprod» := P2M_FubiniStudyChowHeightFormula__Adr_exists_coprod_1094026f3e90
