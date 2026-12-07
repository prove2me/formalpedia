-- Prove2me | solution 1 for GlobalTheory.FinComm.RhoPure.eq_single_of_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:13.928505+00:00
-- url     : https://prove2.me/submissions/57c02461-77a4-474f-9138-a3efb8d78248

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_f5.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocal
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.RhoPure
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.FinComm.RhoPure
theorem _root_.solution (v : Pl F) (a : AF F) (h : ∀ u : AF F, evFin F v u = 0 → u * a = 0) :
    a = LinearMap.inr F (Ainf F) (Af F) (singleFin v (evFin F v a)) := by
  set e : AF F := LinearMap.inr F (Ainf F) (Af F) (singleFin v 1) with he_def
  have he : evFin F v e = 1 := evalV_singleFin_self v 1
  have h1 : (1 - e) * a = 0 := h _ (by rw [map_sub, map_one, he, sub_self])
  have hea : a = e * a := by linear_combination h1
  have key : e * a = LinearMap.inr F (Ainf F) (Af F) (singleFin v (evFin F v (e * a))) := by
    refine Prod.ext ?_ ?_
    · show (0 : Ainf F) * a.1 = 0
      exact zero_mul _
    · show singleFin v 1 * a.2 = singleFin v (evFin F v (e * a))
      apply af_ext
      intro u
      rw [map_mul]
      by_cases hu : u = v
      · subst hu
        rw [evalV_singleFin_self, evalV_singleFin_self, one_mul]
        show evalV F u a.2 = evalV F u (singleFin u 1 * a.2)
        rw [map_mul, evalV_singleFin_self, one_mul]
      · rw [evalV_singleFin_ne hu, evalV_singleFin_ne hu, zero_mul]
  rw [← hea] at key
  exact key
end GlobalTheory.FinComm.RhoPure
