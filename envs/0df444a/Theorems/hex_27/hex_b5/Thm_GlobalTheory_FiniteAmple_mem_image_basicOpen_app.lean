-- Prove2me | Theorems.hex_27.hex_b5.Thm_GlobalTheory_FiniteAmple_mem_image_basicOpen_app
-- name    : GlobalTheory.FiniteAmple.mem_image_basicOpen_app
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:54.946552+00:00
-- url     : https://prove2.me/theorems/27b549e9-200d-5275-a3ed-9e1dd2a7132d
-- title:
--   Finite Ample: mem image basic Open app
-- statement:
--   The Finite Ample construction uses the mem image basic Open app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSecImageNonzeroLocus.lean#L156-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSecImageNonzeroLocus.lean#L156-L177

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteAmple
open Polynomial CategoryTheory
open AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} (f : Y ⟶ X)

theorem GlobalTheory.FiniteAmple.mem_image_basicOpen_app [IsAffineHom f] {V : X.Opens} (hV : IsAffineOpen V) (h : FinFree (f.app V).hom)
    (b : Γ(Y, f ⁻¹ᵁ V)) {x : X} (hx : x ∈ V) :
    (∃ y ∈ Y.basicOpen b, f y = x) ↔ ∃ k, 1 ≤ k ∧ x ∈ X.basicOpen ((revChar _ h b).coeff k) := by sorry
