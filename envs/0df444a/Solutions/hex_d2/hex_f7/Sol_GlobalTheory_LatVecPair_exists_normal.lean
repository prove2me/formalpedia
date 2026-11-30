-- Prove2me | solution 1 for GlobalTheory.LatVecPair.exists_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:38:45.785154+00:00
-- url     : https://prove2.me/submissions/967b5c9e-f6e4-4fef-baa5-8ee0f930b88f

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_LatVecPair_exists_ideal_inv
import Theorems.hex_66.hex_93.Thm_GlobalTheory_LatVecPair_exists_section
import Theorems.hex_79.hex_3b.Thm_GlobalTheory_LatVecPair_isLattice_map
import Theorems.hex_5b.hex_b8.Thm_GlobalTheory_LatVecPair_cons_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatVecPair
theorem _root_.solution {k : ℕ} (Λ : Submodule (𝓞 E) (Fin (k + 1) → E)) (hΛ : Submodule.IsLattice E Λ)
    (h1 : Pi.single 0 1 ∈ Λ) :
    ∃ (e : (Fin (k + 1) → E) ≃ₗ[E] (Fin (k + 1) → E)) (𝔞 : Ideal (𝓞 E)) (L : Submodule (𝓞 E) (Fin k → E)),
      𝔞 ≠ ⊥ ∧ Submodule.IsLattice E L ∧ e (Pi.single 0 1) = Pi.single 0 1 ∧
      ∀ y, ((∀ t ∈ 𝔞, (t : E) * e y 0 ∈ (algebraMap (𝓞 E) E).range) ∧ Fin.tail (e y) ∈ L) ↔ y ∈ Λ := by
  let tl : (Fin (k + 1) → E) →ₗ[E] (Fin k → E) := LinearMap.funLeft E E Fin.succ
  let L : Submodule (𝓞 E) (Fin k → E) := Λ.map (tl.restrictScalars (𝓞 E))
  have hL : Submodule.IsLattice E L := isLattice_map Λ hΛ tl
    (LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.succ_injective k))
  have hLmem : ∀ z, z ∈ L ↔ ∃ y ∈ Λ, Fin.tail y = z := fun z => by
    rw [Submodule.mem_map]
    rfl
  obtain ⟨f, hf⟩ := exists_section Λ L hL hLmem
  have htail0 : ∀ c : E, Fin.tail (Pi.single (0 : Fin (k + 1)) c : Fin (k + 1) → E) = 0 := fun c =>
    funext fun j => by
      show (Pi.single (0 : Fin (k + 1)) c : Fin (k + 1) → E) j.succ = 0
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) c
  let N : (Fin (k + 1) → E) →ₗ[E] (Fin (k + 1) → E) :=
    (LinearMap.single E (fun _ : Fin (k + 1) => E) 0) ∘ₗ f ∘ₗ tl
  have hNapp : ∀ y, N y = Pi.single 0 (f (Fin.tail y)) := fun y => rfl
  have hNN : ∀ y, N (N y) = 0 := by
    intro y
    rw [hNapp, hNapp, htail0, map_zero, Pi.single_zero]
  let e : (Fin (k + 1) → E) ≃ₗ[E] (Fin (k + 1) → E) :=
    LinearEquiv.ofLinearMap (LinearMap.id - N) (LinearMap.id + N)
      (LinearMap.ext fun y => by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
          map_add, hNN]
        abel)
      (LinearMap.ext fun y => by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
          map_sub, hNN]
        abel)
  have heapp : ∀ y, e y = y - N y := fun y => rfl
  let sg : E →ₗ[𝓞 E] (Fin (k + 1) → E) :=
    (LinearMap.single E (fun _ : Fin (k + 1) => E) 0).restrictScalars (𝓞 E)
  let 𝔠 : Submodule (𝓞 E) E := Λ.comap sg
  have h𝔠fg : 𝔠.FG := Submodule.fg_of_fg_map_injective sg (fun a b hab => Pi.single_injective 0 hab)
    (Submodule.FG.of_le hΛ.fg (Submodule.map_comap_le sg Λ))
  have h𝔠1 : (1 : E) ∈ 𝔠 := h1
  obtain ⟨𝔞, ha, h𝔞⟩ := exists_ideal_inv 𝔠 h𝔠fg h𝔠1
  refine ⟨e, 𝔞, L, ha, hL, ?_, fun y => ?_⟩
  · rw [heapp, hNapp, htail0, map_zero, Pi.single_zero, sub_zero]
  · have he0 : e y 0 = y 0 - f (Fin.tail y) := by
      rw [heapp, Pi.sub_apply, hNapp, Pi.single_eq_same]
    have het : Fin.tail (e y) = Fin.tail y := by
      rw [heapp, hNapp]
      funext j
      show y j.succ - (Pi.single (0 : Fin (k + 1)) (f (Fin.tail y)) : Fin (k + 1) → E) j.succ = y j.succ
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), sub_zero]
    rw [he0, het, h𝔞]
    have hsplit : y = Pi.single 0 (y 0 - f (Fin.tail y)) + Fin.cons (f (Fin.tail y)) (Fin.tail y) := by
      rw [cons_eq, ← add_assoc, ← Pi.single_add, sub_add_cancel, ← cons_eq, Fin.cons_self_tail]
    constructor
    · rintro ⟨h0, ht⟩
      rw [hsplit]
      exact Λ.add_mem h0 (hf _ ht)
    · intro hy
      have ht : Fin.tail y ∈ L := (hLmem _).mpr ⟨y, hy, rfl⟩
      refine ⟨?_, ht⟩
      show Pi.single 0 (y 0 - f (Fin.tail y)) ∈ Λ
      rw [eq_sub_of_add_eq hsplit.symm]
      exact Λ.sub_mem hy (hf _ ht)
end GlobalTheory.LatVecPair
