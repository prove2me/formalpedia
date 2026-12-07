-- Prove2me | solution 2 for GlobalTheory.PeriodFormCompare.ordPsi_eq_psiOrd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:22:18.975596+00:00
-- url     : https://prove2.me/submissions/b189008c-4ea8-4ea6-9410-d1ca91b2f3a0

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
theorem solution [IsLocalRing R] (D : DegData R (maximalIdeal R)) (χ : D.toPre.X) :
    ordPsi D.toPre χ = psiOrd D χ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
