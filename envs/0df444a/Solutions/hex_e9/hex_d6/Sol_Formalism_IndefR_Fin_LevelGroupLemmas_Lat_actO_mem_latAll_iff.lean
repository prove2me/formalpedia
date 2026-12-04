-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.actO_mem_latAll_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:32.500208+00:00
-- url     : https://prove2.me/submissions/a9dda731-449c-4c1f-822e-2f0b8390a0b0

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_77.hex_74.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_actO_actO
import Theorems.hex_e1.hex_b2.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_actO_one
import Theorems.hex_57.hex_80.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_actO_mem_latAll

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
theorem _root_.solution {βS : GL (Fin S.rank) (EAf D)} {βT : GL (Fin T.rank) (EAf D)}
    (hfS : Formalism.L2.DIV.IsFrame βS ΛS) (hfT : Formalism.L2.DIV.IsFrame βT ΛT) {g : GA D S} {h : GA D T}
    (hg : Lev.finE S g ∈ Formalism.L2.DIV.St βS) (hh : Lev.finE T h ∈ Formalism.L2.DIV.St βT) (t : WO S T) :
    actO S T g h t ∈ latAll S T ΛS ΛT ↔ t ∈ latAll S T ΛS ΛT := by
  refine ⟨fun ht => ?_, actO_mem_latAll hfS hfT hg hh⟩
  have hg' : Lev.finE S g⁻¹ ∈ Formalism.L2.DIV.St βS := by rw [map_inv]; exact inv_mem hg
  have hh' : Lev.finE T h⁻¹ ∈ Formalism.L2.DIV.St βT := by rw [map_inv]; exact inv_mem hh
  have := actO_mem_latAll hfS hfT hg' hh' ht
  rwa [actO_actO, inv_mul_cancel, inv_mul_cancel, actO_one] at this
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
