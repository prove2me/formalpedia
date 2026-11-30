-- Prove2me | solution 1 for GlobalTheory.T.residue_field_generated_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:42:59.385165+00:00
-- url     : https://prove2.me/submissions/08099092-3844-4cc2-b127-943ea8f9ad86

import Mathlib
import Definitions.hex_e8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpec
import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpecStatement
import Theorems.hex_86.hex_56.Thm_GlobalTheory_residueField_spMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] (x : Sp A), ∃ φ : A →+* (Sp A).residueField x,
    spMap φ = (Sp A).fromSpecResidueField x ∧ Subfield.closure (Set.range φ) = ⊤ := by
  first | exact @GlobalTheory.residueField_spMap | exact GlobalTheory.residueField_spMap | (intros; apply GlobalTheory.residueField_spMap <;> assumption)
end _root_.GlobalTheory.T
