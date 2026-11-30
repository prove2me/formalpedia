-- Prove2me | Theorems.hex_23.hex_7e.Thm_GlobalTheory_SecRingIso_Corresp_over
-- name    : GlobalTheory.SecRingIso.Corresp.over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:14:10.122963+00:00
-- url     : https://prove2.me/theorems/237e154a-2c41-48e6-9b56-c19fb130fc6a
-- title:
--   Corresp: over
-- statement:
--   The Corresp construction uses the over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L458-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRingEquiv.lean#L458-L481

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace

theorem GlobalTheory.SecRingIso.Corresp.over {R : Type} [CommRing R] {X X' Z : Scheme.{0}} {L : LB X} {L' : LB X'}
    {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ : Z ⟶ X} {ψ : Z ⟶ X'} (h : Corresp θ φ ψ)
    (p : X ⟶ Spec (CommRingCat.of R)) (p' : X' ⟶ Spec (CommRingCat.of R)) {n : ℕ} (hn : 1 ≤ n)
    (hθ : ∀ (c : R) (a b d : H0 L' n), (∀ j, fn d j = fn a j + resG X' (le_top : ch L' j ≤ ⊤) (scal p' c) * fn b j) →
      ∀ j, fn (θ n hn d) j = fn (θ n hn a) j + resG X (le_top : ch L j ≤ ⊤) (scal p c) * fn (θ n hn b) j)
    {κ : Type} (s : κ → H0 L' n) (hc : ⨆ i, nonzeroLocus (s i) = ⊤) : φ ≫ p = ψ ≫ p' := by sorry
