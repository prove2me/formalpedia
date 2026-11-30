-- Prove2me | solution 1 for GlobalTheory.CoveringCompare.coveringLemma_iff_of_separableSplitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:13:03.691182+00:00
-- url     : https://prove2.me/submissions/e3c0ac55-b9d3-498b-b882-df4158b6928f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CoveringAndSmoothness
import Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CoveringAbelianLocusSmooth
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoveringAndSmoothnessIffOfSeparableSplitting
import Theorems.hex_e7.hex_f6.Thm_GlobalTheory_CoveringCompare_covered_iff
import Theorems.hex_a3.hex_11.Thm_GlobalTheory_CoveringCompare_splitFibres_of_separableSplitting
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_CoveringCompare_coveringLemma_imp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoveringCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.CoveringCompare
theorem _root_.solution (h : SeparableSplitting) :
    UniformizationBase.CoveringLemma ↔ CoveringAbelianLocusSmooth.CoveringLemma :=
  ⟨coveringLemma_imp, fun hB E _ _ _ H D Xo p W hp hW Y hY i =>
    (covered_iff _ p).2 (hB E H D Xo p W hp hW Y hY i (splitFibres_of_separableSplitting h _))⟩
end GlobalTheory.CoveringCompare
