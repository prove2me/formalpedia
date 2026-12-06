-- Prove2me | solution 1 for GlobalTheory.RepTrivial.repExists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:04:48.105797+00:00
-- url     : https://prove2.me/submissions/e2064f11-1aff-47e2-9ee3-7367b3ae1875

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftHermitianIsometryModLevelSelfDualStatement
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealDivisibleEqZero
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjectiveOfFg
import Theorems.hex_59.hex_fd.Thm_GlobalTheory_AdLat_cap_fv_mem
import Theorems.hex_4c.hex_43.Thm_GlobalTheory_AdLat_cap_fv_nsmul
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_AdLat_lim_nsmul_cancel
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_GenusLatCompare_span_smul_le_iff
import Theorems.hex_24.hex_19.Thm_GlobalTheory_RepTrivial_exists_adelic
import Theorems.hex_fd.hex_de.Thm_GlobalTheory_RepTrivial_fv_mulVec
import Theorems.hex_ab.hex_d0.Thm_GlobalTheory_RepTrivial_fv_sub
import Theorems.hex_5c.hex_2a.Thm_GlobalTheory_RepTrivial_inc_surjective
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_RepTrivial_std_fg
import Theorems.hex_33.hex_79.Thm_GlobalTheory_RepTrivial_std_span
import Theorems.hex_83.hex_c4.Thm_GlobalTheory_T_unitaryGroup_weak_approximation_at_primes
import Theorems.hex_90.hex_c5.Thm_GlobalTheory_UnRep_StdInhab_hermE_one
import Theorems.hex_03.hex_c8.Thm_GlobalTheory_UnRep_StdInhab_isUnE_one_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.RepTrivial
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), RepExists E n := by
  intro E _ _ _ n hur m bad hm hbad Λ io hU hio
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_adelic hur Λ hU hm io hio
  have hinv : ∀ z, (g⁻¹).1 *ᵥ (g.1 *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hinv' : ∀ z, g.1 *ᵥ ((g⁻¹).1 *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hherm : GlobalTheory.UnRep.IsHermForm (IsCMField.complexConj E) (1 : Matrix (Fin n) (Fin n) E) :=
    ⟨IsCMField.complexConj_apply_apply E, IsCMField.complexConj_ne_one E, fun a b => by
      simp [Matrix.one_apply, eq_comm], by simp⟩
  obtain ⟨γ, hγ, t, ht, hc⟩ := GlobalTheory.T.unitaryGroup_weak_approximation_at_primes (maximalRealSubfield E) E (IsCMField.complexConj E) n 1 hherm
    (Algebra.IsQuadraticExtension.finrank_eq_two _ _) (stdLat E n) std_fg std_span g⁻¹ (m * bad) m
    (fun x y => by rw [← hg2, hinv', hinv']) (Nat.mul_pos hm hbad) hm
  have hrat := (hat_rational_points_and_approx (maximalRealSubfield E) E n (stdLat E n) std_fg std_span).1
  have hgv : ∀ v ∈ Λ.La, g.1 *ᵥ fv (maximalRealSubfield E) v ∈
      hat (maximalRealSubfield E) (stdLat E n : Set (Fin n → E)) := fun v hv => by
    rw [← SetLike.mem_coe, ← hg1]
    exact ⟨_, cap_fv_mem _ _ v hv, rfl⟩
  have key : ∀ v ∈ Λ.La, ∃ w ∈ hat (maximalRealSubfield E) (stdLat E n : Set (Fin n → E)),
      t • fv (maximalRealSubfield E) (γ.1 *ᵥ v) = t • (g.1 *ᵥ fv (maximalRealSubfield E) v) + m • w := by
    intro v hv
    obtain ⟨w, hw, e⟩ := hc _ (hgv v hv)
    refine ⟨w, hw, ?_⟩
    rw [← e, ← Matrix.mulVec_mulVec, hinv, ← fv_mulVec, smul_sub]
    abel
  have h1 : ∀ v ∈ Λ.La, t • γ.1 *ᵥ v ∈ stdLat E n := fun v hv => by
    obtain ⟨w, hw, e⟩ := key v hv
    rw [← hrat, cap_fv_nsmul, e]
    exact add_mem (nsmul_mem (hgv v hv) _) (nsmul_mem hw _)
  have h2 : ∀ x ∈ stdLat E n, t • x ∈ (actLat γ.1 Λ).La := fun x hx => by
    have hx' : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ (t • x)) = t • x := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    refine ⟨(γ⁻¹).1 *ᵥ (t • x), (hU _).2 fun w hw => ?_, hx'⟩
    have e := hγ w ((γ⁻¹).1 *ᵥ (t • x))
    rw [hx', GlobalTheory.UnRep.StdInhab.hermE_one, GlobalTheory.UnRep.StdInhab.hermE_one] at e
    obtain ⟨a, ha⟩ := inc_surjective ⟨_, h1 w hw⟩
    obtain ⟨b, hb⟩ := inc_surjective ⟨_, hx⟩
    refine ⟨∑ j, a j * IsCMField.ringOfIntegersComplexConj E (b j), ?_⟩
    simp only [mul_comm (IsCMField.complexConj E _)]
    rw [← e, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha' : (a j : E) = t • (γ.1 *ᵥ w) j := congrFun (congrArg Subtype.val ha) j
    have hb' : (b j : E) = x j := congrFun (congrArg Subtype.val hb) j
    rw [map_mul]
    change (a j : E) * ((IsCMField.ringOfIntegersComplexConj E (b j) : 𝓞 E) : E) = _
    rw [IsCMField.coe_ringOfIntegersComplexConj, ha', hb', Pi.smul_apply, map_nsmul, smul_mul_assoc,
      mul_smul_comm]
  have htriv : ∀ s, t.Coprime s → (actLat γ.1 Λ).TrivAt s := fun s hs =>
    ⟨t, hs, (GlobalTheory.GenusLatCompare.span_smul_le_iff _ _ _).2 (by
      rintro _ ⟨v, hv, rfl⟩
      exact h1 v hv), (GlobalTheory.GenusLatCompare.span_smul_le_iff _ _ _).2 h2⟩
  refine ⟨γ.1, ?_, htriv _ ht.coprime_mul_left_right, htriv _ ht.coprime_mul_right_right, fun v x hx => ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← (GlobalTheory.UnRep.StdInhab.isUnE_one_iff _ _).1 hγ i j]
    rfl
  · obtain ⟨w, hw, e⟩ := key v v.2
    obtain ⟨w', hw', e'⟩ := hg3 v x (funext hx)
    have hME : (m : E) ≠ 0 := by exact_mod_cast hm.ne'
    set u : Fin n → E := (m : E)⁻¹ • (t • (γ.1 *ᵥ (v : Fin n → E) - fun j => (x j : E))) with hu
    have hmu : m • u = t • (γ.1 *ᵥ (v : Fin n → E) - fun j => (x j : E)) := by
      rw [hu, ← Nat.cast_smul_eq_nsmul E m, smul_smul, mul_inv_cancel₀ hME, one_smul]
    have e2 : fv (maximalRealSubfield E) u = t • w' + w := by
      refine lim_nsmul_cancel (maximalRealSubfield E) hm ?_
      rw [← cap_fv_nsmul, hmu, cap_fv_nsmul, fv_sub, smul_sub, e, e', smul_add, smul_add, smul_comm t m]
      abel
    have hu' : u ∈ stdLat E n := by
      rw [← hrat, e2]
      exact add_mem (nsmul_mem hw' _) hw
    obtain ⟨b, hb⟩ := inc_surjective ⟨_, hu'⟩
    refine ⟨t, ht.coprime_mul_right_right, fun j => ⟨b j, ?_⟩⟩
    have hb' : (b j : E) = u j := congrFun (congrArg Subtype.val hb) j
    have := congrFun hmu j
    simp only [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul] at this
    rw [hb']
    exact this.symm
