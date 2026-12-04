-- Prove2me | solution 1 for GlobalTheory.CharSquare.char_inCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:58:19.298765+00:00
-- url     : https://prove2.me/submissions/0f43d4fc-965a-4759-849a-a21ae1cdf66c

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_c0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorEigenspaceStatement
import Definitions.hex_0a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvExpLinearPartIntegralCharMemIntegralGerm
import Definitions.hex_2b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterBoundSelfConjugateDegreeTwoIntegralChar
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_5e.hex_2d.Thm_GlobalTheory_RowLawSquare_col_addP
import Theorems.hex_dd.hex_62.Thm_GlobalTheory_RowLawSquare_hasSubst_sb
import Theorems.hex_33.hex_c1.Thm_GlobalTheory_RowLawSquare_sb_addOf
import Theorems.hex_b2.hex_49.Thm_GlobalTheory_RowLawSquare_substPointsPowerSeries_eval_one
import Theorems.hex_62.hex_84.Thm_GlobalTheory_RowLawSquare_subst_inCol
import Theorems.hex_65.hex_62.Thm_GlobalTheory_RowLawSquare_zc2
import Theorems.hex_a3.hex_39.Thm_GlobalTheory_RowLawSquare_zc_addOf
import Theorems.hex_67.hex_8a.Thm_GlobalTheory_RowLawSquare_zc_addP
import Theorems.hex_b6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_col
import Theorems.hex_5e.hex_32.Thm_GlobalTheory_RowLawSquare_zc_gp
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt
import Theorems.hex_86.hex_eb.Thm_P2M_GlobalTheory_RowLawSquare_sb_pt__081ed428b3ec
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.CharSquare
open GlobalTheory.RowLawSquare
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace GlobalTheory.CharSquare
theorem _root_.solution (col : Fin 2) {f : PS C 1 dd} (hf : Pdiv.ChartF.IsCh Y.B.G.F f) :
    MvPowerSeries.subst (addP (Y.rawSelf p) (gp C _ (0 : Fin 2)) (gp C _ 1)) (inCol col (un1 f)) =
      MvPowerSeries.subst (gp C _ (0 : Fin 2)) (inCol col (un1 f)) *
        MvPowerSeries.subst (gp C _ (1 : Fin 2)) (inCol col (un1 f)) := by
  have z := fun (j : Fin 2) => zc_col (zc_gp (C := C) (κ := Fin 2 × Fin dd) j) col
  have h2 := zc2 (z 0) (z 1)
  have e := congrArg (sb ![RowLawSquare.colOf (gp C _ (0 : Fin 2)) col, RowLawSquare.colOf (gp C _ 1) col]) hf.2
  have hm : ∀ f g : PS C 2 dd, sb ![RowLawSquare.colOf (gp C _ (0 : Fin 2)) col, RowLawSquare.colOf (gp C _ 1) col] (f * g) =
      sb ![RowLawSquare.colOf (gp C _ (0 : Fin 2)) col, RowLawSquare.colOf (gp C _ 1) col] f *
        sb ![RowLawSquare.colOf (gp C _ (0 : Fin 2)) col, RowLawSquare.colOf (gp C _ 1) col] g :=
    fun f g => MvPowerSeries.subst_mul (hasSubst_sb h2) f g
  rw [substPointsPowerSeries_eval_one h2 (zc_addOf Y 0 1), sb_addOf Y h2, hm, substPointsPowerSeries_eval_one h2 (zc_pt 0), substPointsPowerSeries_eval_one h2 (zc_pt 1), sb_pt' h2,
    sb_pt' h2] at e
  rw [subst_inCol (zc_addP Y p (zc_gp _) (zc_gp _)), subst_inCol (zc_gp _), subst_inCol (zc_gp _)]
  have e2 := col_addP Y p (zc_gp (C := C) (0 : Fin 2)) (zc_gp 1) col
  unfold RowLawSquare.colOf at e2
  rw [e2]
  exact e
end GlobalTheory.CharSquare
