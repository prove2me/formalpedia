-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.betaP_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:20.455204+00:00
-- url     : https://prove2.me/submissions/d824e314-182c-4c02-9bad-2a902dba0850

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_f3.hex_b2.Thm_GlobalTheory_PeriodFormCompare_betaZ_eq
import Theorems.hex_fb.hex_25.Thm_GlobalTheory_PeriodFormCompare_ordNat_eq
import Theorems.hex_33.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneratorValues_periodForm_vp_eq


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
theorem _root_.solution {p : ℕ} (hp : IsOverPrime R p) {D : DegPre R} {a b : D.X} (ha : D.PsiIn a ⊤) (hb : D.PsiIn b ⊤)
    (hab : D.PsiIn (a + b) ⊤) : betaP D p a b = (periodForm_vp hp D a b : ℝ) := by
  obtain ⟨e, h1, h2⟩ := ordNat_eq hp
  rw [betaP, periodForm_vp_eq, betaZ_eq ha hb hab, h1, h2]
  simp
end GlobalTheory.PeriodFormCompare
