-- Prove2me | Theorems.hex_0f.hex_a0.Thm_GlobalTheory_NRows_AtPt_exists_wit_pt
-- name    : GlobalTheory.NRows.AtPt.exists_wit_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:12:17.729897+00:00
-- url     : https://prove2.me/theorems/0fa024fe-49a6-5ea0-9589-3bd39c520c5f
-- title:
--   At Pt: exists wit pt
-- statement:
--   The At Pt construction uses the exists wit pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinkedBundlePropertyAfterLargeBaseCoreProperty.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinkedBundlePropertyAfterLargeBaseCoreProperty.lean#L54-L62

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Definitions.hex_e4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsEOfHeq
import Definitions.hex_68.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinkedBundlePropertyAfterLargeBaseCoreProperty
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_76.hex_ff.Thm_GlobalTheory_Mem_Top_GatNum_ofPt
import Theorems.hex_54.hex_b7.Thm_PI_SqfDivDeg_W_pt
import Theorems.hex_44.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_pt
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.AtPt
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.Fc NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {hL : GlobalTheory.Published.LocalLanglandsGL}
variable {N : NExt hL} {S : SExt} {Γ : GeoP} {P : LayP hL}
set_option maxHeartbeats 2000000

theorem GlobalTheory.NRows.AtPt.exists_wit_pt (hN : OverNE N) (H : WitMv (prmR N S Γ).s) {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T}
    {Z : w.Lt}
    (hP : ∀ w Z Wt p0 t nch n xd c, Nonempty (NE hL K B f T w Z Wt p0 t nch n xd c) → Nonempty (RXs t) → ColPin w →
      P K B f T w Z Wt p0 t nch n c)
    {O : Obj2 (w.D Z)} (x : Wit (prmR N S Γ).s K w Z O) (hx : EntC x.ker) (Y : Lay (w.D Z)) (hY : layObj Y = O) (p : LedPart K.C Y) :
    ∃ q : WPt (prmR N S Γ).s K, q.Is p.pt.D (Obj.ofPt p.pt) ∧ EntC q.x.ker ∧ AtWit (p := prmR N S Γ) P q := by sorry
