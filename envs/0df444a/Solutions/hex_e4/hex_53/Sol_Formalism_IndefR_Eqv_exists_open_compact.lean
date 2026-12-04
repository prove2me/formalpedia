-- Prove2me | solution 1 for Formalism.IndefR.Eqv.exists_open_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:09:18.236562+00:00
-- url     : https://prove2.me/submissions/21b32f71-5c6b-4665-acc6-3ab257d159eb

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Theorems.hex_14.hex_40.Thm_Formalism_IndefR_Eqv_ginf_compact
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2a.hex_cc.Thm_Formalism_IndefR_Eqv_MF_frA_nonempty
import Theorems.hex_f8.hex_30.Thm_Formalism_IndefR_Eqv_stabilizer_eq_level_subgroup
import Theorems.hex_38.hex_64.Thm_Formalism_L2_SG_Closed_AutKCompact_holds
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (hS : V.SigOK) (hD : V.IsDefinite) :
    ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧ IsCompact (U : Set (GA D V)) := by
  obtain ⟨F⟩ := MF.frA_nonempty hS
  haveI := ginf_compact F hD
  let fr := MF.toFrames F
  let H : Subgroup (UI.instV fr).Gf :=
    { carrier := (UI.instV fr).Kset
      one_mem' := (Formalism.UG.stabGL (UI.instV fr).Lf).one_mem
      mul_mem' := fun ha hb => (Formalism.UG.stabGL (UI.instV fr).Lf).mul_mem ha hb
      inv_mem' := fun ha => (Formalism.UG.stabGL (UI.instV fr).Lf).inv_mem ha }
  have ho : IsOpen (H : Set (UI.instV fr).Gf) := by
    show IsOpen (UI.instV fr).Kset
    rw [stabilizer_eq_level_subgroup]
    exact (UI.instV fr).topf_open 1 le_rfl
  have hc : IsCompact (H : Set (UI.instV fr).Gf) := Formalism.L2.SG.Closed.AutKCompact_holds (UI.instV fr)
  refine ⟨(Subgroup.prod ⊤ H).map ((UI.brg fr : (UI.instV fr).GA →* GA D V)), ?_, ?_⟩
  · rw [Subgroup.coe_map, Subgroup.coe_prod, Subgroup.coe_top]
    exact (UI.brg fr).toHomeomorph.isOpenMap _ (isOpen_univ.prod ho)
  · rw [Subgroup.coe_map, Subgroup.coe_prod, Subgroup.coe_top]
    exact (isCompact_univ.prod hc).image (UI.brg fr).continuous
end Formalism.IndefR.Eqv
