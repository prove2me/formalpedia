-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.betaZ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:45:44.58348+00:00
-- url     : https://prove2.me/submissions/777676bb-3ed4-448b-ba52-f3edef3e3738

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_4c.hex_0b.Thm_GlobalTheory_PeriodFormCompare_ordPsi_toNat_eq_iff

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
variable [IsDiscreteValuationRing R]
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution {D : DegPre R} {a b : D.X} (ha : D.PsiIn a ⊤) (hb : D.PsiIn b ⊤) (hab : D.PsiIn (a + b) ⊤) :
    betaZ D a b = periodForm_vw D a b := by
  rw [betaZ, (ordPsi_toNat_eq_iff D _).2 ha, (ordPsi_toNat_eq_iff D _).2 hb, (ordPsi_toNat_eq_iff D _).2 hab]
  rfl
end GlobalTheory.PeriodFormCompare
