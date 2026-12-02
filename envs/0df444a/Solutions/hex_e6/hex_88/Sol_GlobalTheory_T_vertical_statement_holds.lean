-- Prove2me | solution 1 for GlobalTheory.T.vertical_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:07:11.50891+00:00
-- url     : https://prove2.me/submissions/34060f4c-30dd-4eb9-a7fb-35249184a19c

import Mathlib
import Definitions.hex_b2.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalStatementHolds
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_9f.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalStatementHoldsStatement
import Theorems.hex_de.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_vertical_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : VerticalStatement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.vertical_holds | exact GlobalTheory.CompanionTheory.Ar.Flat.vertical_holds | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.vertical_holds <;> assumption)
end _root_.GlobalTheory.T
