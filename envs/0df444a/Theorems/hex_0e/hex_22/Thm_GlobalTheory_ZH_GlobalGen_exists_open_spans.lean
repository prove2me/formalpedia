-- Prove2me | Theorems.hex_0e.hex_22.Thm_GlobalTheory_ZH_GlobalGen_exists_open_spans
-- name    : GlobalTheory.ZH.GlobalGen.exists_open_spans
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:25:36.500799+00:00
-- url     : https://prove2.me/theorems/0e225304-8c64-5cc4-bc21-74b48832ac51
-- title:
--   Global Gen: exists open spans
-- statement:
--   The Global Gen construction uses the exists open spans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L212-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L212-L233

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

theorem GlobalTheory.ZH.GlobalGen.exists_open_spans [Finite Γ] {A : Type} [Finite A] {a : ℕ} {G : A → J → Ω} {z : M.Z} {x : Γ}
    (hx : M.Div t x z) (h : dualAt EE z ≤ Submodule.span (M.O z) (Set.range fun k j => G k j / t x ^ a)) :
    ∃ U : Set M.Z, IsOpen U ∧ z ∈ U ∧ ∀ z' ∈ U, Spans EE t a G z' := by sorry
