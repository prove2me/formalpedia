-- Prove2me | solution 1 for GlobalTheory.NonDegPair.formalGroupCocycleLinearTerm_eq_chartLinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:18:57.946708+00:00
-- url     : https://prove2.me/submissions/a65593b4-c535-4f55-95ad-913436ff83bb

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairData
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_ba.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsPairDataStatement
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerateStatement
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateAndRowConditionTwoPairsOfPlaces
import Theorems.hex_75.hex_cb.Thm_GlobalTheory_NonDegPair_coeff_mvExp_of_van
import Theorems.hex_0e.hex_25.Thm_GlobalTheory_NonDegPair_van_add
import Theorems.hex_11.hex_9b.Thm_GlobalTheory_NonDegPair_van_sub
import Theorems.hex_f8.hex_35.Thm_GlobalTheory_NonDegPair_van_h
import Theorems.hex_f8.hex_4c.Thm_GlobalTheory_NonDegPair_sb_gp_three
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_c5.hex_11.Thm_GlobalTheory_ActLimit_TendsS_const
import Theorems.hex_5b.hex_47.Thm_GlobalTheory_RowLawPair_formalAdd_eq_law
import Theorems.hex_65.hex_98.Thm_GlobalTheory_RowLawPair_hAt_eq_sb
import Theorems.hex_58.hex_2a.Thm_GlobalTheory_RowLawPair_zc_gp
import Theorems.hex_57.hex_78.Thm_GlobalTheory_RowLawSquare_exp_gauge_cocycle_second_variable
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_RowLawSquare_mvExp_eq
import Theorems.hex_5e.hex_32.Thm_GlobalTheory_RowLawSquare_zc_gp
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_RowLawSquare_zc_law
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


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
open GlobalTheory GlobalTheory.NonDegPair
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare GlobalTheory.RowLawPair
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] {dd : ℕ}
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd)
  {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] (p : PairData Y d I)
namespace GlobalTheory.NonDegPair
theorem _root_.solution (u : Fin dd → C) : c2 (Y.raw p) u = Y.chartLinearTerm u := by
  have z := fun j : Fin 3 => GlobalTheory.RowLawPair.zc_gp (C := C) (dd := dd) j
  have hv : Van {s : Fin 3 × Fin dd | s.1 = 0}
      (sb ![gp C (Fin dd) (0 : Fin 3), gp C (Fin dd) 1] Y.h + sb ![gp C (Fin dd) (0 : Fin 3), gp C (Fin dd) 2] Y.h -
        sb ![gp C (Fin dd) (0 : Fin 3), law Y (gp C (Fin dd) 1) (gp C (Fin dd) 2)] Y.h) :=
    van_sub (van_add (van_h Y 0 (z 1)) (van_h Y 0 (z 2))) (van_h Y 0 (zc_law Y (z 1) (z 2)))
  have e := exp_gauge_cocycle_second_variable Y (z 0) (z 1) (z 2)
  rw [sb_gp_three, ← mvExp_eq hv.const] at e
  funext μ
  unfold c2 FBChart.chartLinearTerm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [formalAdd_eq_law Y p (z 1) (z 2), hAt_eq_sb, hAt_eq_sb, hAt_eq_sb, ← e, coeff_mvExp_of_van hv]
  intro w hw
  classical
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
  exact Fin.succ_ne_zero _
end GlobalTheory.NonDegPair
