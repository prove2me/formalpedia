-- Prove2me | Theorems.hex_00.hex_97.Thm_GlobalTheory_ZH_DualLattice_exists_lat_dual
-- name    : GlobalTheory.ZH.DualLattice.exists_lat_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:25:01.715689+00:00
-- url     : https://prove2.me/theorems/009787fc-d199-5bf4-996b-9394183d122b
-- title:
--   Dual Lattice: exists lat dual
-- statement:
--   The Dual Lattice construction uses the exists lat dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpanEqSpanMinor.lean#L188-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpanEqSpanMinor.lean#L188-L254

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualLattice
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open Classical
open Matrix

theorem GlobalTheory.ZH.DualLattice.exists_lat_dual : ∀ (o Ω : Type) [CommRing o] [Field Ω]
    [Algebra o Ω] (M : _root_.GlobalTheory.ZH.RatModel o Ω) (J : Type) [Fintype J]
    [DecidableEq J] (n : ℕ) (g : Fin n → J → Ω) (θ : M.Z → Ω),
    (∀ z, θ z ≠ 0 ∧ ∃ W : M.Z.Opens, z ∈ W ∧ ∀ x ∈ W,
      θ z / θ x ∈ M.O x ∧
        θ x / θ z ∈ M.O x) →
    M.HasDiv
      (fun k : J → Fin n => Matrix.det (Matrix.of fun i j => g (k i) j)) →
    ∃ EE : M.Lat J, ∀ z (w : J → Ω),
      w ∈ Submodule.span (M.O z)
          (Set.range fun k j => g k j / θ z) ↔
        ∀ v ∈ EE.E z, w ⬝ᵥ v ∈ M.O z := by sorry
