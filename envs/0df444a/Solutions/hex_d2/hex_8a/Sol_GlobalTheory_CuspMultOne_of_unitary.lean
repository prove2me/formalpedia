-- Prove2me | solution 1 for GlobalTheory.CuspMultOne.of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:41:55.500135+00:00
-- url     : https://prove2.me/submissions/ee5c0594-c27a-4365-a2a8-a4dab240b5ac

import Mathlib
import Definitions.hex_46.hex_4f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOneUnitary_14837e2dca937e24
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIsUnitary
import Definitions.hex_dc.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspSubZeroVEqTop
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_48.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfUnitary
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_85.hex_49.Thm_GlobalTheory_CuspRep_Central_exists_hasCentral
import Theorems.hex_06.hex_50.Thm_GlobalTheory_CuspRep_CuspSub_Iso_hasCentral
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul
import Theorems.hex_ab.hex_ba.Thm_GlobalTheory_UnitaryTwist_exists_pow_mul_isUnitary
import Theorems.hex_eb.hex_34.Thm_GlobalTheory_cuspSub_zero_V_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Published
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspMultOne
namespace GlobalTheory.CuspMultOne
theorem _root_.solution : CuspidalMultiplicityOneUnitary → CuspidalMultiplicityOne := by
  intro h E _ _ _ a π π' e
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact GlobalTheory.cuspSub_zero_V_eq E π π'
  obtain ⟨ω, hω⟩ := GlobalTheory.CuspRep.Central.exists_hasCentral E a π
  have hiso : CuspSub.Iso π π' := Quotient.exact (s := CuspSub.setoid E a) e
  have hω' := hiso.hasCentral hω
  obtain ⟨ν, hν⟩ := GlobalTheory.UnitaryTwist.exists_pow_mul_isUnitary E ω a ha
  have hu := (hω.twist ν).isUnitary_iff.2 hν
  have hu' := (hω'.twist ν).isUnitary_iff.2 hν
  have he : CG.mk (π.twist ν) = CG.mk (π'.twist ν) :=
    Quotient.sound (s := CuspSub.setoid E a) (hiso.twist ν)
  have ht : π.twist ν = π'.twist ν := CuspSub.ext (h E a ha _ _ hu hu' he)
  have h2 : π.twist (ν * ν⁻¹) = π'.twist (ν * ν⁻¹) := by
    rw [CuspSub.twist_mul, CuspSub.twist_mul, ht]
  rw [mul_inv_cancel, CuspSub.twist_one, CuspSub.twist_one] at h2
  rw [h2]
end GlobalTheory.CuspMultOne
