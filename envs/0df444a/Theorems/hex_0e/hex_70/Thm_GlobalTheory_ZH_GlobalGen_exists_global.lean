-- Prove2me | Theorems.hex_0e.hex_70.Thm_GlobalTheory_ZH_GlobalGen_exists_global
-- name    : GlobalTheory.ZH.GlobalGen.exists_global
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:25:42.795132+00:00
-- url     : https://prove2.me/theorems/0e7025b2-a627-5cd5-a5ab-4c3f167c0148
-- title:
--   Global Gen: exists global
-- statement:
--   The Global Gen construction uses the exists global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L235-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L235-L263

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
open DualLattice RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  (EE : M.Lat J) {Γ : Type} (t : Γ → Ω)
variable {t}

theorem GlobalTheory.ZH.GlobalGen.exists_global [IsNoetherianRing o] [Finite Γ] (R : Subalgebra o Ω) (hR : ∀ x, t x ∈ R)
    (h : ∀ z : M.Z, ∃ U : Set M.Z, IsOpen U ∧ z ∈ U ∧ ∃ (A : Type) (_ : Finite A) (a : ℕ) (G : A → J → Ω),
      (∀ k j, G k j ∈ R) ∧ (∀ k, IsSec EE t a (G k)) ∧ ∀ z' ∈ U, Spans EE t a G z') :
    ∃ (A : Type) (_ : Finite A) (a : ℕ) (G : A → J → Ω),
      (∀ k j, G k j ∈ R) ∧ (∀ k, IsSec EE t a (G k)) ∧ ∀ z, Spans EE t a G z := by sorry
