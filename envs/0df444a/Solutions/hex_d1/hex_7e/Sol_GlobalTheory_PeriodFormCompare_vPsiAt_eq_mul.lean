-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.vPsiAt_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:28:26.450597+00:00
-- url     : https://prove2.me/submissions/590419e6-8785-4a78-87ff-74a3c59e2a97

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_90.hex_c5.Thm_GlobalTheory_PeriodFormCompare_isPsiCoord_toUnitK
import Theorems.hex_73.hex_fc.Thm_GlobalTheory_PeriodFormCompare_exists_psiCoord_iff
import Theorems.hex_29.hex_a3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneratorValues_IsCentred_log_norm_p_neg
import Theorems.hex_45.hex_24.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneratorValues_psiVal_eq
import Theorems.hex_5f.hex_b4.Thm_GlobalTheory_PsiCoordLocal_ne_zero_of_coord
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
theorem _root_.solution (hφ : IsCentred φ) {p : ℕ} (hp : IsOverPrime R p) {D : DegPre R} {χ : D.X}
    (hI : D.PsiIn χ ⊤) :
    vPsiAt D (φ.comp (algebraMap R (FractionRing R))) p χ = psiOrdAt_vp hφ hp D χ * -Real.logb p ‖(p : C)‖ := by
  have h := (exists_psiCoord_iff D χ).2 hI
  have h0 := PsiCoordLocal.ne_zero_of_coord h.choose_spec
  rw [vPsiAt, dif_pos h, psiOrdAt_vp, psiVal_eq _ (isPsiCoord_toUnitK h.choose_spec h0)]
  change -Real.logb p ‖φ (algebraMap R _ h.choose)‖ = Real.log ‖φ (algebraMap R _ h.choose)‖ / _ * _
  have := (hφ.log_norm_p_neg hp).2.ne
  simp only [Real.logb]
  field_simp
end GlobalTheory.PeriodFormCompare
