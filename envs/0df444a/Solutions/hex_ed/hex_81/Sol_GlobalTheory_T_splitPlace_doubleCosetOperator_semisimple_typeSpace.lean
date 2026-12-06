-- Prove2me | solution 1 for GlobalTheory.T.splitPlace_doubleCosetOperator_semisimple_typeSpace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:43.881288+00:00
-- url     : https://prove2.me/submissions/173b6a85-74ae-40b6-9c7a-17155074e439

import Mathlib
import Definitions.hex_fd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceDoubleCosetOperatorSemisimpleTypeSpaceStatement
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Theorems.hex_95.hex_f2.Thm_GlobalTheory_ClassPet_classSum_rt
import Theorems.hex_6f.hex_58.Thm_GlobalTheory_ClassPet_congSub_le_umax
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_ClassPet_exists_cosetReps
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_ClassPet_isClassReps_conj
import Theorems.hex_86.hex_68.Thm_GlobalTheory_ClassPet_mem_conj_iff
import Theorems.hex_58.hex_ec.Thm_GlobalTheory_ClassPet_norm_eq_one_of_relIndex
import Theorems.hex_d9.hex_42.Thm_GlobalTheory_ClassPet_petForm_apply
import Theorems.hex_7f.hex_ac.Thm_GlobalTheory_ClassPet_petN_conj
import Theorems.hex_93.hex_63.Thm_GlobalTheory_ClassPet_petN_pos
import Theorems.hex_16.hex_e8.Thm_GlobalTheory_ClassPet_relIndex_conj
import Theorems.hex_ff.hex_47.Thm_GlobalTheory_ClassPet_relIndex_ne_zero_of_cover
import Theorems.hex_c1.hex_e4.Thm_GlobalTheory_ClassPet_rt_mem
import Theorems.hex_f5.hex_b6.Thm_GlobalTheory_ClassRefine_classSum_smaller_level
import Theorems.hex_29.hex_96.Thm_GlobalTheory_CoefDuty_Model_exists_isClassReps
import Theorems.hex_5e.hex_b7.Thm_GlobalTheory_CoefDuty_Model_isBounded_umax
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_CongIndex_finite_index_conj
import Theorems.hex_30.hex_04.Thm_GlobalTheory_DefiniteClassFinite_exists_finset_double_cosets_Umax
import Theorems.hex_53.hex_2c.Thm_GlobalTheory_HeckeNormal_IsReps_card_ne_zero
import Theorems.hex_29.hex_1f.Thm_GlobalTheory_HeckeNormal_eq_smul_of_normal
import Theorems.hex_b1.hex_91.Thm_GlobalTheory_HeckeNormal_form_sum
import Theorems.hex_d0.hex_91.Thm_GlobalTheory_HeckeNormal_form_sum_left
import Theorems.hex_6e.hex_ac.Thm_GlobalTheory_HeckeNormal_sum_mem_sph
import Theorems.hex_76.hex_58.Thm_GlobalTheory_HeckeStdFacts_exists_repsU
import Theorems.hex_a9.hex_cb.Thm_GlobalTheory_HeckeStdFacts_exists_tSet_eq
import Theorems.hex_59.hex_73.Thm_GlobalTheory_HeckeStdFacts_fixed_of_type
import Theorems.hex_09.hex_7a.Thm_GlobalTheory_HeckeStdFacts_heckeD_mem
import Theorems.hex_7a.hex_a1.Thm_GlobalTheory_HeckeStdFacts_heckeD_type
import Theorems.hex_d9.hex_47.Thm_GlobalTheory_HeckeStdFacts_hyp_at
import Theorems.hex_49.hex_ae.Thm_GlobalTheory_InvFormBdd_exists_isInvForm
import Theorems.hex_5d.hex_b8.Thm_GlobalTheory_SplitHeckeComm_doubleCoset_comm
import Theorems.hex_33.hex_de.Thm_GlobalTheory_T_doubleCosetMass_eq_relIndex_mul_mass
import Theorems.hex_fd.hex_6d.Thm_GlobalTheory_T_exists_finset_doubleCosets_conj_maxCompact
import Theorems.hex_fb.hex_fe.Thm_GlobalTheory_T_finite_rational_conj_mem_boundedCompact
import Theorems.hex_56.hex_ac.Thm_GlobalTheory_UnimodMass_finite_dc_of_cover
import Theorems.hex_e0.hex_57.Thm_GlobalTheory_UnimodMass_finite_dc_of_le
import Theorems.hex_5f.hex_20.Thm_GlobalTheory_UnimodMass_mass_conj
import Theorems.hex_49.hex_7a.Thm_GlobalTheory_UnimodMass_mass_pos
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory.UnimodMass
theorem GlobalTheory.UnimodMass.umax_relIndex_conj : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (h : GAf L n), ((Umax L n).map (MulAut.conj h).toMonoidHom).relIndex (Umax L n) ≠ 0 ∧ ((Umax L n).map (MulAut.conj h).toMonoidHom).relIndex (Umax L n) = (Umax L n).relIndex ((Umax L n).map (MulAut.conj h).toMonoidHom) := by
  intro L _ _ _ n h
  set U := Umax L n with hUdef
  set V := U.map (MulAut.conj h).toMonoidHom with hVdef
  haveI hW : Finite (DC (GQ L n) (U ⊓ V)) := finite_dc_of_cover (GlobalTheory.T.exists_finset_doubleCosets_conj_maxCompact L n h)
  have hb : IsBounded U := ⟨{1}, fun κ hκ => ⟨1, by simp, by simpa using hκ⟩⟩
  have hU : ∀ t : GAf L n, Finite {γ : GQ L n // t⁻¹ * (γ : GAf L n) * t ∈ U} := fun t => GlobalTheory.T.finite_rational_conj_mem_boundedCompact L n U hb t
  have hV : ∀ t : GAf L n, Finite {γ : GQ L n // t⁻¹ * (γ : GAf L n) * t ∈ V} := by
    intro t
    haveI := hU (t * h)
    refine Finite.of_injective (fun x : {γ : GQ L n // t⁻¹ * (γ : GAf L n) * t ∈ V} =>
      (⟨x.1, ?_⟩ : {γ : GQ L n // (t * h)⁻¹ * (γ : GAf L n) * (t * h) ∈ U})) ?_
    · have hx : t⁻¹ * ((x.1 : GQ L n) : GAf L n) * t ∈ U.map (MulAut.conj h).toMonoidHom := x.2
      rw [Subgroup.mem_map_equiv] at hx
      simpa [MulAut.conj_symm_apply, mul_assoc] using hx
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg Subtype.val hab)
  obtain ⟨h1, e1⟩ := GlobalTheory.T.doubleCosetMass_eq_relIndex_mul_mass (GAf L n) (GQ L n) (U ⊓ V) U inf_le_left hW hU
  obtain ⟨h2, e2⟩ := GlobalTheory.T.doubleCosetMass_eq_relIndex_mul_mass (GAf L n) (GQ L n) (U ⊓ V) V inf_le_right hW hV
  have e3 : mass (GQ L n) V = mass (GQ L n) U := mass_conj (GQ L n) U h
  haveI : Finite (DC (GQ L n) U) := finite_dc_of_le (Γ := GQ L n) (W := U ⊓ V) inf_le_left
  have hpos := mass_pos (Γ := GQ L n) (K := U) hU
  rw [Subgroup.inf_relIndex_left] at h1 e1
  rw [Subgroup.inf_relIndex_right] at h2 e2
  refine ⟨h1, ?_⟩
  rw [e3] at e2
  have : (V.relIndex U : ℚ) = (U.relIndex V : ℚ) := mul_right_cancel₀ hpos.ne' (e1.symm.trans e2)
  exact_mod_cast this
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.maxCompactUnitary_conj_relIndex_eq : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (h : GAf L n), ((Umax L n).map (MulAut.conj h).toMonoidHom).relIndex (Umax L n) ≠ 0 ∧ ((Umax L n).map (MulAut.conj h).toMonoidHom).relIndex (Umax L n) = (Umax L n).relIndex ((Umax L n).map (MulAut.conj h).toMonoidHom) := by
  first | exact @GlobalTheory.UnimodMass.umax_relIndex_conj | exact GlobalTheory.UnimodMass.umax_relIndex_conj | (intros; apply GlobalTheory.UnimodMass.umax_relIndex_conj <;> assumption)
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
theorem petForm_rt (hβ : IsInvForm a β) {f f' : GAf L n → a.W} (hf : f ∈ NG.AFall L n a.ρ)
    (hf' : f' ∈ NG.AFall L n a.ρ) (h : GAf L n) :
    petForm a β hβ (NG.rt L n h f) (NG.rt L n h f') = petForm a β hβ f f' := by
  classical
  obtain ⟨p1, i1⟩ := lev_spec hf
  obtain ⟨p2, i2⟩ := lev_spec hf'
  have hN : 0 < lev f * lev f' := Nat.mul_pos p1 p2
  have j1 : InvAt (lev f * lev f') f := i1.mul_right _
  have j2 : InvAt (lev f * lev f') f' := i2.mul_left _
  obtain ⟨⟨N', hN', hc⟩, -, -⟩ := GlobalTheory.CongIndex.finite_index_conj L n (Umax L n) umax_bounded h (lev f * lev f') hN
  obtain ⟨hr1, k1⟩ := rt_mem a hf hN' j1 hc
  obtain ⟨hr2, k2⟩ := rt_mem a hf' hN' j2 hc
  rw [petForm_apply a β hβ hr1 hr2 hN' k1 k2, petForm_apply a β hβ hf hf' hN j1 j2]
  unfold petN
  rw [classSum_rt]
  have hJle : (congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom ≤ congSub L n (lev f * lev f') := by
    intro x hx
    rw [mem_conj_iff] at hx
    have hx' := hc _ hx
    show NG.Cong L n (lev f * lev f') x
    have e : h⁻¹ * (h * x * h⁻¹) * h = x := by group
    rwa [e] at hx'
  have hJU := hJle.trans (congSub_le_umax (L := L) (n := n) (lev f * lev f'))
  have huni := (GlobalTheory.T.maxCompactUnitary_conj_relIndex_eq L n h⁻¹).2
  have hidx := relIndex_conj h (congSub_le_umax N') hJU huni
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hJle (congSub_le_umax (L := L) (n := n) (lev f * lev f'))
  have hKne := congSub_relIndex_ne_zero (L := L) (n := n) hN'
  have hne : ((congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom).relIndex (congSub L n (lev f * lev f')) ≠ 0 := by
    intro h0; apply hKne; rw [← hidx, ← hmul, h0, zero_mul]
  rw [refine_eq a β hβ (congSub_bounded _) hJle hne (reps_spec hN) (isClassReps_conj (reps_spec hN') h) hf hf'
    (fun κ hκ g => by rw [j1 κ hκ g, j2 κ hκ g]), ← hidx, ← hmul, Nat.cast_mul]
  have h1 : (((congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom).relIndex (congSub L n (lev f * lev f')) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 hne
  have h2 : ((congSub L n (lev f * lev f')).relIndex (Umax L n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (congSub_relIndex_ne_zero hN)
  field_simp
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
theorem GlobalTheory.ClassPet.classSum_eq_pet : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n)
    (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ), IsInvForm a β → ∃ B, IsPetersson a B ∧ ∀ (J : Subgroup (GAf L n)) (χ : J →* ℂˣ)
    (T : Finset (GAf L n)), IsBounded J → (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) →
    IsClassReps J T → ∃ c : ℝ, 0 < c ∧ ∀ f ∈ NG.TypeSp a.ρ J χ, ∀ f' ∈ NG.TypeSp a.ρ J χ,
    classSum a β J T f f' = (c : ℂ) * B f f' := by
  intro L _ _ _ n a β hβ
  open GlobalTheory.ClassPet in
  refine ⟨petForm a β hβ, ?_, ?_⟩
  · intro f hf f' hf'
    obtain ⟨p1, i1⟩ := GlobalTheory.ClassPet.lev_spec hf
    obtain ⟨p2, i2⟩ := GlobalTheory.ClassPet.lev_spec hf'
    have hN : 0 < GlobalTheory.ClassPet.lev f * GlobalTheory.ClassPet.lev f' := Nat.mul_pos p1 p2
    have j1 := i1.mul_right (GlobalTheory.ClassPet.lev f')
    have j2 := i2.mul_left (GlobalTheory.ClassPet.lev f)
    refine ⟨?_, fun hne => ?_, fun h => GlobalTheory.ClassPet.petForm_rt a β hβ hf hf' h⟩
    · rw [GlobalTheory.ClassPet.petForm_apply a β hβ hf hf' hN j1 j2, GlobalTheory.ClassPet.petForm_apply a β hβ hf' hf hN j2 j1,
        GlobalTheory.ClassPet.petN_conj a β hβ]
    · rw [GlobalTheory.ClassPet.petForm_apply a β hβ hf hf p1 i1 i1]
      exact GlobalTheory.ClassPet.petN_pos a β hβ p1 hf i1 hne
  · intro J χ T hJ ⟨N, hN, hχ⟩ hT
    have hle : GlobalTheory.ClassPet.congSub L n N ≤ J := fun κ hκ => (hχ κ hκ).1
    have hne : (GlobalTheory.ClassPet.congSub L n N).relIndex J ≠ 0 := GlobalTheory.ClassPet.congSub_relIndex_le hN hJ hle
    have hU : (GlobalTheory.ClassPet.congSub L n N).relIndex (Umax L n) ≠ 0 := GlobalTheory.ClassPet.congSub_relIndex_ne_zero hN
    refine ⟨((GlobalTheory.ClassPet.congSub L n N).relIndex (Umax L n) : ℝ) / ((GlobalTheory.ClassPet.congSub L n N).relIndex J : ℝ),
      div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hU)) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)), ?_⟩
    intro f hf f' hf'
    have hχ' : ∀ κ (h : κ ∈ GlobalTheory.ClassPet.congSub L n N), χ ⟨κ, hle h⟩ = 1 := fun κ h => (hχ κ h).2
    have hev : ∀ {u : GAf L n → a.W}, u ∈ NG.TypeSp a.ρ J χ → ∀ (κ : J) g,
        u (g * (κ : GAf L n)) = ((χ κ : ℂˣ) : ℂ) • u g := fun hu κ g => congrFun (hu.2 κ) g
    have hinvN : ∀ {u : GAf L n → a.W}, u ∈ NG.TypeSp a.ρ J χ → GlobalTheory.ClassPet.InvAt N u := by
      intro u hu κ hκ g
      have := hev hu ⟨κ, hle hκ⟩ g
      rw [hχ' κ hκ, Units.val_one, one_smul] at this
      exact this
    have hinvJ : ∀ κ ∈ J, ∀ g, β (f (g * κ)) (f' (g * κ)) = β (f g) (f' g) := by
      intro κ hκ g
      have e1 := hev hf ⟨κ, hκ⟩ g
      have e2 := hev hf' ⟨κ, hκ⟩ g
      simp only at e1 e2
      rw [e1, e2, LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.conj_mul',
        GlobalTheory.ClassPet.norm_eq_one_of_relIndex hle hne χ hχ' ⟨κ, hκ⟩]
      simp
    have hr := GlobalTheory.ClassPet.refine_eq a β hβ hJ hle hne hT (GlobalTheory.ClassPet.reps_spec hN) hf.1 hf'.1 hinvJ
    rw [GlobalTheory.ClassPet.petForm_apply a β hβ hf.1 hf'.1 hN (hinvN hf) (hinvN hf'), GlobalTheory.ClassPet.petN, hr]
    have h1 : ((GlobalTheory.ClassPet.congSub L n N).relIndex J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hne
    have h2 : ((GlobalTheory.ClassPet.congSub L n N).relIndex (Umax L n) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hU
    push_cast
    field_simp
end
end
section
open ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.HeckeStdFacts
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
end GlobalTheory.HeckeStdFacts
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
namespace GlobalTheory.HeckeNormal
open GlobalTheory.HeckeStdFacts GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
theorem sum_semisimple (a : NG.AlgWt L n) (s : SplitPlace L) {α : GAf L n} (hα : TrivOutside {s.v} α)
    {R : Finset (GAf L n)} (h : IsReps s.v α R) (c : ℂ) {f : GAf L n → a.W} (hf : f ∈ sph a s.v) (μ : ℂ)
    (hμ : c • ∑ γ ∈ R, NG.rt L n γ (c • ∑ γ ∈ R, NG.rt L n γ f - μ • f) = μ • (c • ∑ γ ∈ R, NG.rt L n γ f - μ • f)) :
    c • ∑ γ ∈ R, NG.rt L n γ f = μ • f := by
  obtain ⟨β, hβ⟩ := GlobalTheory.InvFormBdd.exists_isInvForm L n a
  obtain ⟨B, hB, -⟩ := GlobalTheory.ClassPet.classSum_eq_pet L n a β hβ
  obtain ⟨R', h'⟩ : ∃ R', IsReps s.v α⁻¹ R' := exists_repsU s.v α⁻¹
  have key := eq_smul_of_normal B (sph a s.v) (c • ∑ γ ∈ R, NG.rt L n γ)
    ((starRingEnd ℂ c * R.card / R'.card) • ∑ γ ∈ R', NG.rt L n γ)
    (fun x hx h0 => by
      by_contra hne
      have := (hB x hx.1 x hx.1).2.1 hne
      rw [h0] at this
      simp at this)
    (fun x hx => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      exact Submodule.smul_mem _ _ (sum_mem_sph hα h hx))
    (fun x hx => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      exact Submodule.smul_mem _ _ (sum_mem_sph (triv_inv hα) h' hx))
    (fun x hx y hy => by
      rw [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smulₛₗ,
        LinearMap.smul_apply, map_smul, form_sum_left hB h hx hy, form_sum hB h' hx hy, smul_eq_mul, smul_eq_mul]
      have := h'.card_ne_zero
      field_simp)
    (fun x hx => by
      have conv : ∀ (δ x : GAf L n), (∃ k₁ ∈ Umax L n, ∃ k₂ ∈ Umax L n, TrivOutside {s.v} k₁ ∧ TrivOutside {s.v} k₂ ∧
          x = k₁ * δ * k₂) ↔ ∃ k₁ ∈ locK n s.v, ∃ k₂ ∈ locK n s.v, x = k₁ * δ * k₂ := fun δ x =>
        ⟨fun ⟨k₁, h₁, k₂, h₂, t₁, t₂, e⟩ => ⟨k₁, ⟨h₁, t₁⟩, k₂, ⟨h₂, t₂⟩, e⟩,
          fun ⟨k₁, h₁, k₂, h₂, e⟩ => ⟨k₁, h₁.1, k₂, h₂.1, h₁.2, h₂.2, e⟩⟩
      have e := GlobalTheory.SplitHeckeComm.doubleCoset_comm L n a.W s α α⁻¹ R R' hα (triv_inv hα)
        (fun y hy => h.2 y ((conv _ _).1 hy)) (fun y hy => (conv _ _).2 (h.1 y hy))
        (fun y hy => h'.2 y ((conv _ _).1 hy)) (fun y hy => (conv _ _).2 (h'.1 y hy)) x
        (fun κ h1 h2 => hx.2 κ ⟨h1, h2⟩)
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
        smul_comm]
      simp only [LinearMap.sum_apply]
      rw [e]) hf μ
  simp only [LinearMap.smul_apply, LinearMap.sum_apply] at key
  exact key hμ
end GlobalTheory.HeckeNormal
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
namespace GlobalTheory.HeckeNormal
open GlobalTheory.HeckeStdFacts GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
theorem tN_semisimple : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (J : Subgroup (GAf L n)) (χ : J →* ℂˣ) (B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield L)))), (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → NG.HypOutside J χ B → ∀ (s : SplitPlace L) (ϖ : s.v.adicCompletion (maximalRealSubfield L)) (k : ℕ), s.v ∉ B → IsUnif L s.v ϖ → 1 ≤ k → k ≤ n → ∀ f ∈ NG.TypeSp a.ρ J χ, ∀ μ : ℂ, NG.tN J s ϖ k (NG.tN J s ϖ k f - μ • f) = μ • (NG.tN J s ϖ k f - μ • f) → NG.tN J s ϖ k f = μ • f := by
  intro L _ _ _ n a J χ B hN hB s ϖ k hv hϖ _ _ f hf μ hμ
  obtain ⟨α, hα, hset⟩ := exists_tSet_eq (n := n) s ϖ k hϖ
  obtain ⟨R, h⟩ : ∃ R, IsReps s.v α R := exists_repsU s.v α
  have hT : ∀ g ∈ NG.TypeSp a.ρ J χ, NG.tN J s ϖ k g = ((s.q : ℂ) ^ (k * (n - 1)))⁻¹ • ∑ γ ∈ R, NG.rt L n γ g := by
    intro g hg
    unfold NG.tN
    rw [heckeD_type hB hv (fun γ hγ => (hset γ).2 (h.1 γ hγ)) (fun x hx => h.2 x ((hset x).1 hx)) hg]
  have hg : NG.tN J s ϖ k f - μ • f ∈ NG.TypeSp a.ρ J χ :=
    sub_mem (Submodule.smul_mem _ _ (heckeD_mem hN hB hv hϖ k hf)) (Submodule.smul_mem _ _ hf)
  rw [hT _ hg, hT f hf] at hμ
  rw [hT f hf]
  exact sum_semisimple a s hα h _
    ⟨hf.1, fun κ hκ => fixed_of_type hB hv hf κ ((hyp_at hB hv κ hκ.2).1.2 hκ.1) hκ.2⟩ μ hμ
end GlobalTheory.HeckeNormal
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (J : Subgroup (GAf L n)) (χ : J →* ℂˣ) (B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield L)))), (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → NG.HypOutside J χ B → ∀ (s : SplitPlace L) (ϖ : s.v.adicCompletion (maximalRealSubfield L)) (k : ℕ), s.v ∉ B → IsUnif L s.v ϖ → 1 ≤ k → k ≤ n → ∀ f ∈ NG.TypeSp a.ρ J χ, ∀ μ : ℂ, NG.tN J s ϖ k (NG.tN J s ϖ k f - μ • f) = μ • (NG.tN J s ϖ k f - μ • f) → NG.tN J s ϖ k f = μ • f := by
  first | exact @GlobalTheory.HeckeNormal.tN_semisimple | exact GlobalTheory.HeckeNormal.tN_semisimple | (intros; apply GlobalTheory.HeckeNormal.tN_semisimple <;> assumption)
