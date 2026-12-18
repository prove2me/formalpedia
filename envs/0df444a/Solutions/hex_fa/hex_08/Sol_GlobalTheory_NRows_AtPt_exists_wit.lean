-- Prove2me | solution 1 for GlobalTheory.NRows.AtPt.exists_wit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T09:45:25.774433+00:00
-- url     : https://prove2.me/submissions/50942d4f-667e-4c64-8588-cbd083032031

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Definitions.hex_e4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsEOfHeq
import Definitions.hex_68.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinkedBundlePropertyAfterLargeBaseCoreProperty
import Theorems.hex_0f.hex_a0.Thm_GlobalTheory_NRows_AtPt_exists_wit_pt
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_Fc_RowL_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_c0.hex_28.Thm_GlobalTheory_Mem_Top_Bl_positionOf_ind
import Theorems.hex_76.hex_ff.Thm_GlobalTheory_Mem_Top_GatNum_ofPt
import Theorems.hex_54.hex_b7.Thm_PI_SqfDivDeg_W_pt
import Theorems.hex_44.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_pt
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
namespace GlobalTheory.NRows.AtPt
theorem _root_.solution (hN : OverNE N) (H : WitMv (prmR N S Γ).s) {K : Ctx} (β : BPt K)
    (hβ : β.Is (sAnd (IsGoodE (prmR N S Γ).s) (memberProperty P))) :
    ∃ q : WPt (prmR N S Γ).s K, q.Is β.D β.O ∧ EntC q.x.ker ∧ AtWit (p := prmR N S Γ) P q :=
  positionOf_ind (P := GoodE (prmR N S Γ).s) (R := fun K X f T c => memberProperty P K X f T c →
      ∀ (Y : Lay X.toD7) (_ : layObj Y = c.O) (p : LedPart K.C Y),
      ∃ q : WPt (prmR N S Γ).s K, q.Is p.pt.D (Obj.ofPt p.pt) ∧ EntC q.x.ker ∧ AtWit (p := prmR N S Γ) P q)
    (fun _ _ _ _ _ _ _ g hP => g.1.elim fun b hb => exists_wit_pt hN H hP (b.wit g.2) hb)
    hβ.1 hβ.2 β.Y β.hY β.p
end GlobalTheory.NRows.AtPt
