-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spUniq.map_mem_etaSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T11:39:58.057484+00:00
-- url     : https://prove2.me/submissions/9e4803de-26c9-4a70-bbc5-228758260bab

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_d0.hex_f0.Thm_UpperTheory_TNZ_Grp_P_spUniq_mem_etaSp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.TNZ.Grp.P_spUniq
theorem _root_.solution {W' : Type} [AddCommGroup W'] [Module ℂ W'] {ρ : Representation ℂ (LG G) W}
    {ρ' : Representation ℂ (LG G) W'} (F : ρ.IntertwiningMap ρ') {w : W} (hw : w ∈ G.etaSp ρ) :
    F w ∈ G.etaSp ρ' := by
  rw [mem_etaSp] at hw ⊢
  intro m hm
  rw [← F.isIntertwining, hw m hm, map_smul]
end UpperTheory.TNZ.Grp.P_spUniq
