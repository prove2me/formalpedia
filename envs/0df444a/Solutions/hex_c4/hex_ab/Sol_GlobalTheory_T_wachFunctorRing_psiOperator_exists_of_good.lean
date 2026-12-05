-- Prove2me | solution 1 for GlobalTheory.T.wachFunctorRing_psiOperator_exists_of_good
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:06:36.862659+00:00
-- url     : https://prove2.me/submissions/00c3d395-21e8-4b81-be86-c0158d1d70c5

import Mathlib
import Definitions.hex_9d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorRingPsiOperatorExistsOfGood
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_7a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorRingPsiOperatorExistsOfGoodStatement
import Theorems.hex_15.hex_4e.Thm_GlobalTheory_Cyc_phi_free
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_NL_CycRing_rings_cyclotomic
import Theorems.hex_d7.hex_56.Thm_GlobalTheory_NL_FreeEE_free
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_PsiOp_eq_zero_of_mem_pow
import Theorems.hex_d4.hex_c2.Thm_GlobalTheory_PsiOp_psi_add
import Theorems.hex_4b.hex_10.Thm_GlobalTheory_PsiOp_psi_gam
import Theorems.hex_0f.hex_29.Thm_GlobalTheory_PsiOp_psi_single
import Theorems.hex_7a.hex_3e.Thm_P2M_GlobalTheory_PsiOp__E__E_d477e25bc5b1
import Theorems.hex_a7.hex_66.Thm_P2M_GlobalTheory_PsiOp__E_u_b5ff98878f83
import Theorems.hex_14.hex_5e.Thm_P2M_GlobalTheory_PsiOp_psi__mul_5f55adc0671e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.PsiOp
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
theorem isUnit_πpow (m : ℕ) : IsUnit (algebraMap (LetA O n) W.EE (letπ ^ m)) := by
  rw [map_pow]; exact W.EE_π.pow m
end GlobalTheory.PsiOp
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.PsiOp
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
theorem tf (hO : ∀ c : PowerSeries O, ((PD.p : ℕ) : PowerSeries O) * c = 0 → c = 0)
    (x : W.EE) (hx : ((PD.p : ℕ) : W.EE) * x = 0) : x = 0 := by
  refine eq_zero_of_mem_pow W x fun k => ?_
  obtain ⟨a, m, hm⟩ := W.EE_dense x k
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.1 hm
  have h1 : algebraMap (LetA O n) W.EE (((PD.p : ℕ) : LetA O n) * a) ∈
      Ideal.span {((PD.p : ℕ) : W.EE) ^ (k + 1)} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨-e, ?_⟩
    rw [map_mul, map_natCast]
    linear_combination (algebraMap (LetA O n) W.EE (letπ ^ m)) * hx - ((PD.p : ℕ) : W.EE) * he
  obtain ⟨b, hb⟩ := W.EE_sat _ _ h1
  have hab : a = ((PD.p : ℕ) : LetA O n) ^ k * b := by
    have h2 : ((PD.p : ℕ) : LetA O n) * (a - ((PD.p : ℕ) : LetA O n) ^ k * b) = 0 := by
      rw [mul_sub, hb]; ring
    funext i
    have hi : ((PD.p : ℕ) : PowerSeries O) * (a i - ((PD.p : ℕ) : PowerSeries O) ^ k * b i) = 0 := by
      simpa using congrFun h2 i
    have := hO _ hi
    rw [sub_eq_zero] at this
    simpa using this
  obtain ⟨w, hw⟩ := isUnit_πpow W m
  refine ⟨(algebraMap (LetA O n) W.EE b + e) * ↑w⁻¹, ?_⟩
  have hw' : (w : W.EE) * ↑w⁻¹ = 1 := w.mul_inv
  rw [← hw, hab, map_mul, map_pow, map_natCast] at he
  linear_combination (↑w⁻¹ : W.EE) * he - x * hw'
end GlobalTheory.PsiOp
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory.PsiOp
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
theorem psi_exists {l : ℕ} [NeZero l] (hp : PD.p = l)
    (hO : ∀ c : PowerSeries O, ((PD.p : ℕ) : PowerSeries O) * c = 0 → c = 0)
    (hex : ∀ x : W.EE, ∃! c : Fin l → W.EE, x = ∑ j : Fin l,
      (algebraMap (LetA O n) W.EE (1 + letπ)) ^ (j : ℕ) * (W.φE : W.EE →+* W.EE) (c j)) :
    ∃ ψ : W.EE →ₗ[O] W.EE, (∀ a x, ψ (W.φE a * x) = a * ψ x) ∧
      (∀ g x, ψ (W.γE g x) = W.γE g (ψ x)) ∧
      ∀ j < l, ∀ a, ψ (algebraMap (LetA O n) W.EE (1 + letπ) ^ j * W.φE a) = if j = 0 then a else 0 := by
  have hu : (algebraMap (LetA O n) W.EE (1 + letπ)) ^ l =
      (W.φE : W.EE →+* W.EE) (algebraMap (LetA O n) W.EE (1 + letπ)) := (φE_u W hp).symm
  have htf : ∀ x : W.EE, (l : W.EE) * x = 0 → x = 0 := by
    intro x hx
    refine tf W hO x ?_
    rw [hp]; exact hx
  refine ⟨{ toFun := psi hex, map_add' := psi_add hex, map_smul' := fun o x => ?_ }, ?_, ?_, ?_⟩
  · simp only [RingHom.id_apply, Algebra.smul_def]
    have := psi_φmul hex (algebraMap O W.EE o) x
    rwa [show (W.φE : W.EE →+* W.EE) (algebraMap O W.EE o) = algebraMap O W.EE o from
      W.φE.commutes o] at this
  · exact fun a x => psi_φmul hex a x
  · intro g x
    have h1 : ∀ a, W.γE g (W.γE g⁻¹ a) = a := fun a => by
      rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgHom.one_apply]
    have h2 : ∀ a, W.γE g⁻¹ (W.γE g a) = a := fun a => by
      rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgHom.one_apply]
    exact psi_gam hex hu (W.γE g : W.EE →+* W.EE) (W.γE g⁻¹ : W.EE →+* W.EE) h1 h2
      (fun a => φE_γE W g a) htf x
  · exact fun j hj a => psi_single hex j hj a
end GlobalTheory.PsiOp
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.NL.FreeEE
set_option maxHeartbeats 1000000
theorem ee_free : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ x : W.EE, ∃! c : Fin l → W.EE, x = ∑ j : Fin l, algebraMap (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) W.EE ((1 : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) + (letπ : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))))) ^ (j : ℕ) * W.φE (c j) := by
  intro D HW F l _ K s LL h W
  obtain ⟨hdvr, hcomp, hl0, hlu, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  have hφ : W.φ₀ = GlobalTheory.Cyc.phi l ↥(OL LL) :=
    (GlobalTheory.NL.CycRing.rings_cyclotomic D HW l K s LL h).choose_spec.2.1
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  haveI := W.EE_complete
  have hl0' : ((l : ℕ) : PowerSeries ↥(OL LL)) ≠ 0 := by
    intro h0
    apply hl0
    have := congrArg PowerSeries.constantCoeff h0
    simpa using this
  have hA : ∀ a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)),
      (((D.loc l).PD K).p : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) * a = 0 → a = 0 := by
    intro a ha
    funext i
    have := congrFun ha i
    simp only [Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply, hp] at this ⊢
    exact (mul_eq_zero.1 this).resolve_left hl0'
  have hQ : letφ W.φ₀ (letπ : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) =
      letπ * fun _ => W.q₀ := by
    funext i
    simp only [letφ, AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, letπ, Pi.mul_apply]
    exact W.φ₀_X
  have key : ∀ (c : Fin l → LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))
      (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))),
      (∑ j : Fin l, ((1 + letπ) ^ (j : ℕ) * letφ W.φ₀ (c j) :
        LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) i =
        ∑ j : Fin l, (1 + PowerSeries.X) ^ (j : ℕ) * GlobalTheory.Cyc.phi l ↥(OL LL) (c j (i - 1)) := by
    intro c i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, letπ, letφ, AlgHom.pi_apply,
      AlgHom.comp_apply, Pi.evalAlgHom_apply, hφ]
  have hb : ∀ y : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)), ∃! c : Fin l → LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)),
      y = ∑ j : Fin l, (1 + letπ) ^ (j : ℕ) * letφ W.φ₀ (c j) := by
    intro y
    choose z hz using fun i => (GlobalTheory.Cyc.phi_free l ↥(OL LL) hl0 hlu (y i)).exists
    refine ⟨fun j i => z (i + 1) j, ?_, fun c hc => ?_⟩
    · funext i
      rw [key]
      simp only [sub_add_cancel]
      exact hz i
    · funext j i
      have h2 := congrFun hc (i + 1)
      rw [key] at h2
      have h3 := (GlobalTheory.Cyc.phi_free l ↥(OL LL) hl0 hlu (y (i + 1))).unique
        (y₁ := fun j => c j (i + 1 - 1)) h2 (hz (i + 1))
      simpa using congrFun h3 j
  intro x
  have hfree := free (algebraMap (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) W.EE) W.φE.toRingHom
    (fun j : Fin l => (1 + letπ) ^ (j : ℕ)) ((D.loc l).PD K).p letπ
    (letφ W.φ₀).toRingHom
    W.EE_π (fun a => W.φE_ext a) (fun _ => W.q₀) hQ W.EE_dense W.EE_sat hA hb x
  simp only [map_pow] at hfree
  exact hfree
end GlobalTheory.NL.FreeEE
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.etaleRing_free_over_frobenius_image : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ x : W.EE, ∃! c : Fin l → W.EE, x = ∑ j : Fin l, algebraMap (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) W.EE ((1 : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) + (letπ : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))))) ^ (j : ℕ) * W.φE (c j) := by
  first | exact @GlobalTheory.NL.FreeEE.ee_free | exact GlobalTheory.NL.FreeEE.ee_free | (intros; apply GlobalTheory.NL.FreeEE.ee_free <;> assumption)
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
namespace GlobalTheory
theorem psiE_exists : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∃ ψ : W.EE →ₗ[↥(OL LL)] W.EE, (∀ a x, ψ (W.φE a * x) = a * ψ x) ∧ (∀ g x, ψ (W.γE g x) = W.γE g (ψ x)) ∧ ∀ j < l, ∀ a, ψ (algebraMap (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) W.EE ((1 : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) + (letπ : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))))) ^ j * W.φE a) = if j = 0 then a else 0 := by
  intro D HW F l _ K s LL h
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  refine GlobalTheory.PsiOp.psi_exists ((HW l).W K s LL h) hp ?_ (fun x => GlobalTheory.T.etaleRing_free_over_frobenius_image D HW F l K s LL h x)
  intro c hc
  rcases mul_eq_zero.1 hc with h0 | h0
  · exfalso
    rw [hp] at h0
    have h1 : ((l : ℕ) : ↥(OL LL)) = 0 := by
      have := congrArg PowerSeries.constantCoeff h0
      simpa using this
    have h2 : ((l : ℕ) : ↥LL.1) = 0 := by
      have := congrArg Subtype.val h1
      simpa using this
    exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h2
  · exact h0
end GlobalTheory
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∃ ψ : W.EE →ₗ[↥(OL LL)] W.EE, (∀ a x, ψ (W.φE a * x) = a * ψ x) ∧ (∀ g x, ψ (W.γE g x) = W.γE g (ψ x)) ∧ ∀ j < l, ∀ a, ψ (algebraMap (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) W.EE ((1 : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) + (letπ : (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))))) ^ j * W.φE a) = if j = 0 then a else 0 := by
  first | exact @GlobalTheory.psiE_exists | exact GlobalTheory.psiE_exists | (intros; apply GlobalTheory.psiE_exists <;> assumption)
