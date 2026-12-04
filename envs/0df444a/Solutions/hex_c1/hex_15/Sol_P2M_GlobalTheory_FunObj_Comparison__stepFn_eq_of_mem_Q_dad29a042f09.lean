-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__stepFn_eq_of_mem_Q_dad29a042f09
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:59.094036+00:00
-- url     : https://prove2.me/submissions/c2c8cfab-538e-4cfd-8963-d2a7bf94355b

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_1c.hex_1f.Thm_P2M_GlobalTheory_FunObj_Comparison__parPhi_eq_94c729934bf6
import Theorems.hex_b9.hex_39.Thm_P2M_GlobalTheory_FunObj_Comparison__isRed_54b31a86eb84
import Theorems.hex_6c.hex_b1.Thm_P2M_GlobalTheory_FunObj_Comparison__compat_of_isRes_2e42c7728437
import Theorems.hex_ff.hex_db.Thm_P2M_GlobalTheory_FunObj_Comparison__isIx_ixOf_dc44775d4e98
import Theorems.hex_4a.hex_8a.Thm_P2M_GlobalTheory_FunObj_Comparison__stepFn_of_mem_Q_1b4ed90e21c0
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8b.hex_fc.Thm_GlobalTheory_StepLifts_places_apart
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable (G : GridData L sc) (t : T) (w : Pl D.host.E)
open Classical
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution {μ₀ : T} (hL : L.Is μ₀) (hw : w ∈ L.Q t) {j a b : ℕ} (ha : a = D.R.r + j * D.R.t)
    (hb : b = D.R.r + (j + 1) * D.R.t) (N : Matrix (Fin b) (Fin a) (OA D)) :
    stepFn L t w j ((N.map (cptO w)).submatrix (ixOf G t w hb) (ixOf G t w ha)) =
      if H : LowZero D.R.r (N.map (resS D.host.F w)) ∧ IsUnit (topL D.R.r (N.map (resS D.host.F w))).det then
        (L.xiR t w H.2.unit : ℂ) else 0 := by
  have hw' : w ∉ L.Pg := fun h => Finset.disjoint_left.1 (GlobalTheory.StepLifts.places_apart L hL t).2 h hw
  refine (congrFun (stepFn_of_mem_Q t w hw' hw j) _).trans ?_
  exact parPhi_eq (isRed w) (isIx_ixOf G t w ha) (isIx_ixOf G t w hb) (compat_of_isRes (hL.xi_tame t w) (hL.xiR t w hw)) N
end GlobalTheory.FunObj.Comparison₂
