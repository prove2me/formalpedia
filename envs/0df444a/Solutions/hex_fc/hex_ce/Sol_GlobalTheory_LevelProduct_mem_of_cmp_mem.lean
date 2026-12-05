-- Prove2me | solution 1 for GlobalTheory.LevelProduct.mem_of_cmp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:56:24.63163+00:00
-- url     : https://prove2.me/submissions/5b482ef9-3257-4456-b576-9732db9dbb59

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Theorems.hex_57.hex_32.Thm_P2M_GlobalTheory_LevelProduct_piece_inv__b6c44d4fca64
import Theorems.hex_92.hex_52.Thm_P2M_GlobalTheory_LevelProduct_piece_conj__2f16edf92584
import Theorems.hex_fe.hex_52.Thm_GlobalTheory_LevelProduct_int_of_mem_St
import Theorems.hex_4e.hex_d6.Thm_GlobalTheory_LevelProduct_mem_St_of_int
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_LevelProduct_redFn_piece
import Theorems.hex_c3.hex_37.Thm_GlobalTheory_LevelProduct_resS_phi_pos
import Theorems.hex_3e.hex_a5.Thm_GlobalTheory_LevelProduct_finE_cmp
import Theorems.hex_b6.hex_3a.Thm_GlobalTheory_LevelProduct_int_of_local
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f0.hex_f3.Thm_GlobalTheory_AdeleBaseChange_exists_toAd
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
open GlobalTheory GlobalTheory.LevelProduct
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
namespace GlobalTheory.LevelProduct
theorem _root_.solution (hH : L.P.H = ⊥) {g : GA D V} (hf : g ∈ GfC V) (h : ∀ v, cmp V v g ∈ levG V β L) :
    g ∈ levG V β L := by
  obtain ⟨ι, hι⟩ := GlobalTheory.AdeleBaseChange.exists_toAd D.host.F D.host.E
  have hxv : ∀ v, piece (phi_idem' v) (finE V g) ∈ lev D.sp.cm V.gram β L := fun v => by
    have : finE V (cmp V v g) ∈ lev D.sp.cm V.gram β L := (h v).2
    rwa [finE_cmp] at this
  have hSt : ∀ v, piece (phi_idem' v) (finE V g) ∈ St β := fun v => parLev_St (hxv v).1
  have hS : finE V g ∈ St β := by
    refine mem_St_of_int (fun i j => ?_) (fun i j => ?_)
    · refine int_of_local hι _ ((1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) i j) fun v => ?_
      have := int_of_mem_St (hSt v) i j
      rw [piece_conj'] at this
      exact this
    · refine int_of_local hι _ ((1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) i j) fun v => ?_
      have := int_of_mem_St ((St β).inv_mem (hSt v)) i j
      rw [piece_inv', piece_conj'] at this
      exact this
  have hr : ∀ PP : Pl D.host.E, redFn β PP (finE V g) =
      redFn β PP (piece (phi_idem' (PP.under (𝓞 D.host.F))) (finE V g)) := fun PP =>
    (redFn_piece (phi_idem _) _ hS PP (resS_phi_pos rfl)).symm
  refine ⟨hf, mem_lev.2 ⟨mem_parLev.2 ⟨finE_mem_UA V g, hS, fun PP hP => ?_, fun PP hP => ?_⟩, ?_⟩⟩
  · rw [hr PP]
    exact parLev_g (hxv _).1 hP
  · rw [hr PP]
    exact parLev_q (hxv _).1 hP
  · rw [hH]
    refine Subgroup.mem_bot.2 (funext fun PP => ?_)
    show upperLeftBlock L.hr (redFn β PP.1 _) = 1
    rw [hr PP.1]
    have h2 := (hxv (PP.1.under (𝓞 D.host.F))).2
    rw [hH] at h2
    exact congrFun (Subgroup.mem_bot.1 h2) PP
end GlobalTheory.LevelProduct
