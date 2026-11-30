-- Prove2me | solution 1 for Formalism.MainNotions.N.archimedeanSignatureMatching_of_jointCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:38:24.913141+00:00
-- url     : https://prove2.me/submissions/fdc7af74-1720-4141-a9e3-2208afcb6c73

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ad.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfJointCond
import Theorems.hex_d8.hex_ec.Thm_Formalism_MainNotions_N_rootsBar_pow
import Theorems.hex_5c.hex_36.Thm_Formalism_MainNotions_N_card_rootsBar
import Theorems.hex_9b.hex_af.Thm_Formalism_MainNotions_N_rootsBar_frob
import Theorems.hex_55.hex_1f.Thm_Formalism_MainNotions_N_rootsBar_list_prod
import Theorems.hex_11.hex_ea.Thm_Formalism_MainNotions_N_inertiaCharpoly_eq_of_iso
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (h42 : Formalism.MainNotions.SumRepresentations.Conclusion42 D) (ha : GlobalDatumTwistCondition D) (hb : GlobalDatumTwistDualCondition D) :
    Formalism.MainNotions.ArithmeticCylinders.ArchimedeanSignatureMatching D := by
  intro σ k v
  refine ⟨?_, hb σ k v⟩
  have : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  obtain ⟨hocc, hcsd, hTw, hdz, hsp, hreg⟩ := ha
  obtain ⟨i, hi⟩ := hocc σ
  obtain ⟨Sig, hSig, hBCV⟩ := (h42 i σ hi).2.1
  have hBc : IsBcSig D i σ Sig := ⟨hi, hSig, (h42 i σ hi).1.2, hBCV⟩
  have hlab : D.nd.lab k σ v = (Sig.map fun p =>
      (D.naut.items₂ k (D.naut.plGw k v) (D.naut.locG p.π (D.naut.plGw k v))) ^ p.d).prod := by
    rw [D.naut.lab_loc i k σ v, ← hSig.2.2 _ (hsp k v), inertiaCharpoly_eq_of_iso D hTw]
  have hne : ∀ p ∈ Sig, D.naut.items₂ k (D.naut.plGw k v) (D.naut.locG p.π (D.naut.plGw k v)) ≠ 0 := by
    intro p hp h0
    have h1 := hdz i σ Sig hBc p hp k v
    rw [h0, Polynomial.natDegree_zero] at h1
    have := (hSig.1 p hp).1
    omega
  refine ⟨Sig.map fun p => (p.a, p.d,
    Formalism.CyclotomicNorms.rootsBar (D.naut.items₂ k (D.naut.plGw k v) (D.naut.locG p.π (D.naut.plGw k v)))), ?_, ?_, ?_⟩
  · rw [D.bc_tie i σ Sig hSig (hcsd i σ Sig hBc) (hreg i σ Sig hBc), List.map_map]
    rfl
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨by rw [card_rootsBar]; exact hdz i σ Sig hBc p hp k v, rootsBar_frob _⟩
  · rw [hlab, rootsBar_list_prod, List.map_map, List.map_map]
    · congr 1
      refine List.map_congr_left fun p _ => ?_
      exact rootsBar_pow _ _
    · intro a ha'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha'
      exact pow_ne_zero _ (hne p hp)
end Formalism.MainNotions.N
