-- Prove2me | solution 1 for GlobalTheory.IsoTriv.expPt_lgPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:24:22.927284+00:00
-- url     : https://prove2.me/submissions/0585530c-3b51-4f36-9ea8-eb766252a45e

import Mathlib
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Theorems.hex_37.hex_5d.Thm_GlobalTheory_FGDepth_subst_lg_expOf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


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
open GlobalTheory GlobalTheory.IsoTriv
open NumberField IsDedekindDomain MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.LawLog GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns
open ReciprocityTheory.ChartRestriction.G.TB (dAct)
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ} {σ : Type}
variable (G : LogFGL v d)
namespace GlobalTheory.IsoTriv
theorem _root_.solution {x : Fin d → MvPowerSeries σ C} (hx : ∀ i, constantCoeff (x i) = 0) :
    expPt G (lgPt G x) = x := by
  funext i
  have h := subst_comp_subst_apply (hasSubst_of_constantCoeff_zero G.lg_const) (hasSubst_of_constantCoeff_zero hx)
    (expOf G i)
  rw [subst_lg_expOf, subst_X (hasSubst_of_constantCoeff_zero hx)] at h
  exact h.symm
end GlobalTheory.IsoTriv
