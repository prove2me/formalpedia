-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.exists_isPrimeIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:56:30.339801+00:00
-- url     : https://prove2.me/submissions/d5bec30a-4309-4ca7-a60a-29346db52c4d

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_UnitaryHeckeBaseChange_under_cP
import Theorems.hex_52.hex_fa.Thm_GlobalTheory_UnitaryHeckeBaseChange_eq_or_eq_cP
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
import Theorems.hex_34.hex_9d.Thm_GlobalTheory_UnitaryHeckeBaseChange_fst_mul
import Theorems.hex_d1.hex_55.Thm_GlobalTheory_UnitaryHeckeBaseChange_fst_add
import Theorems.hex_50.hex_23.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_mul
import Theorems.hex_ef.hex_b7.Thm_GlobalTheory_UnitaryHeckeBaseChange_ev_add
import Theorems.hex_05.hex_b4.Thm_GlobalTheory_UnitaryHeckeBaseChange_exists_isIndicator
import Theorems.hex_cf.hex_e7.Thm_GlobalTheory_UnitaryHeckeBaseChange_isPlaceIdem_iff
import Theorems.hex_7d.hex_1c.Thm_GlobalTheory_UnitaryHeckeBaseChange_place_comp
import Theorems.hex_77.hex_ea.Thm_GlobalTheory_UnitaryHeckeBaseChange_tie_iff
import Theorems.hex_a8.hex_47.Thm_GlobalTheory_UnitaryHeckeBaseChange_idem_of
import Theorems.hex_8a.hex_92.Thm_GlobalTheory_UnitaryHeckeBaseChange_delta_conj
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_19.hex_9d.Thm_GlobalTheory_IdemSupport_delta_conj
import Theorems.hex_8a.hex_ff.Thm_GlobalTheory_IdemSupport_eq_or_eq_cP
import Theorems.hex_37.hex_dd.Thm_GlobalTheory_IdemSupport_ev_add
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_IdemSupport_place_comp
import Theorems.hex_eb.hex_ad.Thm_GlobalTheory_IdemSupport_tie_iff
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (h : IsCMExt F E σ)
include h
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : ∃ e f, IsPrimeIdem σ P e f := by
  obtain ⟨a, he⟩ := exists_isIndicator P
  obtain ⟨e, rfl⟩ := (bijective_toAdele h).2 a
  obtain ⟨ε, hε⟩ := exists_isIndicator (P.under (𝓞 F))
  rw [← isPlaceIdem_iff] at hε
  have hc := place_comp (E := E) hε
  have hi := idem_of h he
  have ht := (tie_iff hi he.1 P).2 he
  by_cases hP : cP h P = P
  · refine ⟨e, e, Or.inr ⟨rfl, ⟨_, ε, hε, (bijective_toAdele h).1 (he.unique
      ⟨hc.1, fun Q hQ => hc.2.1 Q (congrArg _ hQ), fun Q hQ => hc.2.2 Q fun h' => ?_⟩)⟩, ht⟩⟩
    exact (eq_or_eq_cP h h').elim hQ fun h'' => hQ (h''.trans hP)
  · have he' := delta_conj h he
    refine ⟨e, _, Or.inl ⟨⟨⟨hi, (bijective_toAdele h).1 ?_, _, ε, hε, (bijective_toAdele h).1 ?_⟩, ht⟩, rfl⟩⟩
    · rw [RingHom.map_mul, RingHom.map_zero]
      refine IsIndicator.unique (S := ∅) ⟨by rw [fst_mul, he.1, zero_mul], fun _ hQ => hQ.elim, fun Q _ => ?_⟩
        ⟨rfl, fun _ hQ => hQ.elim, fun _ _ => rfl⟩
      rw [ev_mul]
      by_cases hQ : Q = P
      · subst hQ
        rw [he'.2.2 Q (Ne.symm hP), mul_zero]
      · rw [he.2.2 Q hQ, zero_mul]
    · rw [RingHom.map_add]
      refine IsIndicator.unique ⟨by rw [fst_add, he.1, he'.1, add_zero], fun Q hQ => ?_, fun Q hQ => ?_⟩ hc
      · rw [ev_add]
        rcases eq_or_eq_cP h hQ with rfl | rfl
        · rw [he.2.1 Q rfl, he'.2.2 Q (Ne.symm hP), add_zero]
        · rw [he.2.2 _ hP, he'.2.1 _ rfl, zero_add]
      · rw [ev_add, he.2.2 Q fun h' => hQ (congrArg _ h'),
          he'.2.2 Q fun h' => hQ ((congrArg _ h').trans (under_cP h P)), add_zero]
end GlobalTheory.UnitaryHeckeBaseChange
