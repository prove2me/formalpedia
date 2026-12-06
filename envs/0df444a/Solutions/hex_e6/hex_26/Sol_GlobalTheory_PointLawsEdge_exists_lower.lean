-- Prove2me | solution 1 for GlobalTheory.PointLawsEdge.exists_lower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:42:42.872223+00:00
-- url     : https://prove2.me/submissions/e5332f5b-9d68-4f93-860b-486e9adec17d

import Mathlib
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_63.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodFormAdditiveBalancedPosDefBoundedRank
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_BetaAdd_main
import Theorems.hex_9a.hex_32.Thm_GlobalTheory_PointLawsEdge_coord_ne_zero
import Theorems.hex_b4.hex_de.Thm_GlobalTheory_PointLawsEdge_exists_radius
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointLawsEdge
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
theorem solution {Y : Model Xo c β} {p : ℕ} (hp : 1 < p) {C : SCF p} {P : PointsOfFlagModel.PtC Y C} (A : DatAt Y P) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a : A.Ylat, a ≠ 0 → κ ≤ A.beta a a := by
  have := A.noeth
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨ρ, h0, h1, h2⟩ := exists_radius ((intO ↥C.S).subtype.comp A.f) (fun a => (A.f a).2) A.f_loc
  have hco := PsiCoordLocal.main A.R A.U.D A.normal
  have hneg := Real.logb_neg hp' h0 h1
  refine ⟨2 * -Real.logb p ρ, by linarith, fun a ha => ?_⟩
  rw [DatAt.beta, (GlobalTheory.BetaAdd.main A.R A.U.D _ _ p A.normal (fun a => (A.f a).2) (coord_ne_zero A)).2]
  obtain ⟨r₀, hr₀, -, hmem, -⟩ := (hco a).1
  have h : ∃ r, PsiCoord A.U.D.toPre a r := ⟨r₀, hr₀⟩
  obtain ⟨u, hu⟩ := (hco a).2.1 r₀ _ hr₀ h.choose_spec
  have hrm : h.choose ∈ maximalIdeal A.R := hu ▸ Ideal.mul_mem_left _ _ (hmem ha)
  have := Real.logb_le_logb_of_le hp' (norm_pos_iff.2 (coord_ne_zero A a _ h.choose_spec)) (h2 _ hrm)
  simp only [vPsiAt, dif_pos h]
  linarith
