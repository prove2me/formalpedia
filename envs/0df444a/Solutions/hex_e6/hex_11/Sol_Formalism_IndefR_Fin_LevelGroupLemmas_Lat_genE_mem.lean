-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.genE_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:50.743925+00:00
-- url     : https://prove2.me/submissions/bef43e37-877a-454b-957f-88121ae5da5d

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_10.hex_93.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genL_mem
import Theorems.hex_40.hex_a0.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftE_smul_mem
import Theorems.hex_23.hex_a4.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_sR_mem_intAf
import Theorems.hex_97.hex_ed.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genL_eq_genE
import Theorems.hex_48.hex_5d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genE_add_left
import Theorems.hex_6a.hex_03.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genE_smul_left
import Theorems.hex_cb.hex_11.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genE_zero_left
import Theorems.hex_1c.hex_29.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genE_add_right
import Theorems.hex_44.hex_c4.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genE_smul_right
import Theorems.hex_39.hex_a7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_genE_zero_right
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution {α : Af D.host.F} (hα : α ∈ intAf D.host.F) {a : D.host.E} (ha : a ∈ D.host.AA)
    {τ : Fin T.rank → EAf D} (hτ : τ ∈ Formalism.L2.Herm.hatL (F := D.host.F) ΛT)
    {σ : Fin S.rank → EAf D} (hσ : σ ∈ Formalism.L2.Herm.hatL (F := D.host.F) ΛS) :
    genE (eToEAf D a * ((1 : D.host.E) ⊗ₜ[D.host.F] α)) τ σ ∈ latAll S T ΛS ΛT := by
  induction hτ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    induction hσ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      have hm := genL_mem (S := S) (T := T) (ΛS := ΛS) (ΛT := ΛT) hα ha hs ht
      rw [genL_eq_genE] at hm
      exact hm
    | zero => rw [genE_zero_right]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [genE_add_right]; exact add_mem hy hy'
    | smul r y _ hy =>
      rw [Subring.smul_def, genE_smul_right]
      exact liftE_smul_mem (sR_mem_intAf r.2) _ hy
  | zero => rw [genE_zero_left]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [genE_add_left]; exact add_mem hx hx'
  | smul r x _ hx =>
    rw [Subring.smul_def, genE_smul_left]
    exact liftE_smul_mem r.2 _ hx
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
