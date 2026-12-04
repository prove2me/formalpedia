-- Prove2me | solution 1 for GlobalTheory.Mem.HFld.finite_qBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:15.685054+00:00
-- url     : https://prove2.me/submissions/1b761f78-1f18-427e-b185-b297993ea820

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_6a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameCfgRefl
import Definitions.hex_3f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteColumnConfigurationsWitnesses
import Theorems.hex_66.hex_9d.Thm_Formalism_DV_GaussP_algebraMap_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HFld
open Formalism.L2.DIV
namespace GlobalTheory.Mem.HFld
theorem _root_.solution {P : Pre} (ξ : Formalism.L2.Host.HChar P.host.E) : (qBound ξ).Finite := by
  classical
  unfold qBound
  split_ifs with hf
  · refine (hf.biUnion fun v _ => Ideal.finite_factors
      (I := Ideal.map (algebraMap (𝓞 P.host.F) (𝓞 P.host.E)) v.asIdeal) ?_).subset ?_
    · rw [Ideal.zero_eq_bot, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
      exact v.ne_bot
    · rintro Q ⟨v, hv, hQ⟩
      refine Set.mem_biUnion hv ?_
      show Q.asIdeal ∣ _
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
      exact hQ.ge
  · exact Set.finite_empty
end GlobalTheory.Mem.HFld
