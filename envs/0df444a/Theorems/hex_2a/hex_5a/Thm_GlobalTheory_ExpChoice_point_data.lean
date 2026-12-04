-- Prove2me | Theorems.hex_2a.hex_5a.Thm_GlobalTheory_ExpChoice_point_data
-- name    : GlobalTheory.ExpChoice.point_data
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:25:16.544297+00:00
-- url     : https://prove2.me/theorems/2a5adbaa-a22e-5bd4-b2aa-28a30fa45113
-- title:
--   Exp Choice: point data
-- statement:
--   The Exp Choice construction uses the point data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowerSectionSpecialFibre.lean#L174-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowerSectionSpecialFibre.lean#L174-L199

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibre
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ExpChoice
variable {X : Scheme.{0}} [IsIntegral X]
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.ExpChoice.point_data {z : X} [IsDiscreteValuationRing (X.presheaf.stalk z)] (π : Γ(X, ⊤))
    (hπ0 : fnOf ⊤ trivial π ≠ 0) (hz : z ∉ X.basicOpen π) (L : LB X) (τ : L.ι → X.functionFieldˣ) (hL : L.IsLB)
    (hr : IsRatSec L τ) :
    ∃ (p : X.functionField) (m t : ℤ), p ≠ 0 ∧ 1 ≤ m ∧
      (∀ u, UnitAt z u → ∀ k : ℤ, RegAt z (u * p ^ k) ↔ 0 ≤ k) ∧
      (∃ u, UnitAt z u ∧ fnOf ⊤ trivial π = u * p ^ m) ∧
      ∀ i, z ∈ L.U i → ∃ v, UnitAt z v ∧ (τ i : X.functionField) = v * p ^ t := by sorry
