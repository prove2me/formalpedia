-- Prove2me | solution 1 for GlobalTheory.RowTest.colOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:12:14.288428+00:00
-- url     : https://prove2.me/submissions/f15929d3-8bf5-49e4-b5d2-a29975131739

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Theorems.hex_02.hex_9c.Thm_GlobalTheory_RowTest_fin_mul
import Theorems.hex_fe.hex_23.Thm_GlobalTheory_RowTest_map_rat
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_96.hex_36.Thm_GlobalTheory_CoefModel_rhoH_toHilb
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_c3.hex_84.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPlusSubgroup_mem_cols
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual rowForm Cols)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (θ : InfFam D)
variable {θ}
namespace GlobalTheory.RowTest
theorem _root_.solution (hθ : IsInfFam θ) {Ψ : GLf G → WtSp G} (hl : ∀ γ g, Ψ (ratIn G γ * g) = rhoW G γ (Ψ g))
    (hr : ∀ g, ∀ k ∈ G.Kplus, Ψ (g * k) = Ψ g) : colOf θ Ψ ∈ Cols G θ := by
  refine (GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.mem_cols G θ _).2 fun γ g k => ?_
  obtain ⟨γE, hU, hγ⟩ := γ.2
  have hm : Bridge.IsRatMat (Xp G) γ γE := hγ.symm
  have hk : Formalism.UG.bc (Lev.swapAE D) k.1.1 ∈ G.Kplus := k.2
  unfold colOf
  rw [fin_mul γ ⟨γE, hU⟩ hm g k.1, hr _ _ hk, hl]
  exact (congrArg (GlobalTheory.CoefModel.toHilb (LaP G) (posDef_dual G)) (map_rat hθ _ _ γ γE hm _)).trans
    (GlobalTheory.CoefModel.rhoH_toHilb (LaP G) (posDef_dual G) _ _).symm
end GlobalTheory.RowTest
