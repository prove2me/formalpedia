-- Prove2me | solution 1 for GlobalTheory.Mem.DfGen.standIn_rowsStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:57:08.649569+00:00
-- url     : https://prove2.me/submissions/90d6f1fe-c238-49ed-9b2a-a4ea50d999fb

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_56.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandIns
import Theorems.hex_80.hex_a4.Thm_GlobalTheory_Mem_DfGen_subsingleton_std
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6a.hex_9f.Thm_GlobalTheory_MemN_shaOK_shaTrue
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DfGen
attribute [local instance] GlobalTheory.Mem.Col2.starE
namespace GlobalTheory.Mem.DfGen
theorem _root_.solution (B : Base) (C : Cols B) (hC : SpectralModel.ColsPos C) (n : C.Tup → ℕ)
    (e0 : ∀ u, (C.mem u).P.Mt ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n C.mu0)))
    (eT : ∀ u a, (C.PTw u a).Mt ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n a)))
    (L : ∀ a, Rows.OLat B.O (B.embLL.comp B.OtoLL) (EuclideanSpace ℂ (Fin (n a))))
    (mt : B.places.Pl → C.Tup) (hmt : ∀ w, mt (B.places.conj w) = mt w) :
    StandIn (rowsStd B C hC n e0 eT L mt hmt) where
  drows := rfl
  d0 := rfl
  dall := rfl
  delp := rfl
  ft := inferInstanceAs (IsEmpty Empty)
  mult := fun a j hj => subsingleton_std (if_neg hj)
  io := fun _ _ => rfl
  mj := fun _ => subsingleton_std rfl
  mt := fun _ _ => subsingleton_std rfl
  eMt := fun _ _ => rfl
  bu := fun _ _ _ => rfl
  ij := fun _ _ _ => ⟨rfl, rfl⟩
  eta := fun _ _ => rfl
  sha := shaOK_shaTrue B.toPre
  kap := fun V S N G j _ _ τ =>
    ⟨fun i => (aPlusB_int B j τ i).choose_spec.symm,
     fun c => by
       show ((-(aMinusB_int B j τ c).choose : ℤ) : ℚ) = -aMinusB B j τ c
       push_cast
       rw [← (aMinusB_int B j τ c).choose_spec]⟩
end GlobalTheory.Mem.DfGen
