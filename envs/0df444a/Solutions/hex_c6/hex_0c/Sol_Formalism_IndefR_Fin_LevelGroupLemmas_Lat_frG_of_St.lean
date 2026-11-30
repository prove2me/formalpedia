-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.frG_of_St
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:34.767082+00:00
-- url     : https://prove2.me/submissions/6c5ec797-fdfd-4f43-9cb3-af373f5b4c71

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL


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
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (g : GA D V) (hg : Lev.finE V g ∈ Formalism.L2.DIV.St β) :
    ∃ y : GL (Fin V.rank) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E),
      (frG V β g : Matrix (Fin V.rank) (Fin V.rank) (EAf D)) = intM y ∧
      ∀ PP, Formalism.L2.DIV.redFn β PP (Lev.finE V g) = Formalism.UG.bc (Formalism.L2.DIV.resS D.host.F PP) y := by
  obtain ⟨y, hy⟩ := hg
  refine ⟨y, ?_, fun PP => ?_⟩
  · unfold frG
    rw [← hy]
    show ((β⁻¹ * (β * Formalism.L2.DIV.intGL D.host.F D.host.E V.rank y * β⁻¹) * β : GL (Fin V.rank) (EAf D)) :
      Matrix (Fin V.rank) (Fin V.rank) (EAf D)) = _
    rw [show β⁻¹ * (β * Formalism.L2.DIV.intGL D.host.F D.host.E V.rank y * β⁻¹) * β =
      Formalism.L2.DIV.intGL D.host.F D.host.E V.rank y by group]
    rfl
  · rw [← hy]; exact Formalism.L2.DIV.redFn_frGL β PP y
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
