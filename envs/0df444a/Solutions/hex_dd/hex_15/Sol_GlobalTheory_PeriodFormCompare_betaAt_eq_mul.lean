-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.betaAt_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:12.893482+00:00
-- url     : https://prove2.me/submissions/8c1294e2-5fd3-4581-81ec-0212c9e62294

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_d1.hex_7e.Thm_GlobalTheory_PeriodFormCompare_vPsiAt_eq_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
variable [IsLocalRing R] {C : Type} [NormedField C]
variable {φ : FractionRing R →+* C}
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution (hφ : IsCentred φ) {p : ℕ} (hp : IsOverPrime R p) {D : DegPre R} {a b : D.X}
    (ha : D.PsiIn a ⊤) (hb : D.PsiIn b ⊤) (hab : D.PsiIn (a + b) ⊤) :
    betaAt D (φ.comp (algebraMap R (FractionRing R))) p a b =
      periodFormAt_vp hφ hp D a b * -Real.logb p ‖(p : C)‖ := by
  rw [betaAt, vPsiAt_eq_mul hφ hp ha, vPsiAt_eq_mul hφ hp hb, vPsiAt_eq_mul hφ hp hab]
  simp only [periodFormAt_vp, periodForm, psiOrdAt_vp]
  ring
end GlobalTheory.PeriodFormCompare
