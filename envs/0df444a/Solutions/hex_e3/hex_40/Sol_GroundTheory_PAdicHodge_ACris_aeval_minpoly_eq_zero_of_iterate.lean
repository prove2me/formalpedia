-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.aeval_minpoly_eq_zero_of_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:51:04.720855+00:00
-- url     : https://prove2.me/submissions/96fcd3f2-709b-41e5-a08a-bdf746ed7c88

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Theorems.hex_9a.hex_11.Thm_GroundTheory_PAdicHodge_iterate_map_eq_pow_mul
import Theorems.hex_f6.hex_88.Thm_GroundTheory_PAdicHodge_homogEval_mul
import Theorems.hex_b1.hex_64.Thm_GroundTheory_PAdicHodge_map_homogEval
import Theorems.hex_55.hex_33.Thm_GroundTheory_PAdicHodge_map_pow_mul_pow
import Theorems.hex_0a.hex_71.Thm_GroundTheory_PAdicHodge_map_eq_zero_of_pow_mul_eq_zero
import Theorems.hex_57.hex_7c.Thm_GroundTheory_PAdicHodge_ACris_iterate_phiPlus_algebraMap_padic
import Theorems.hex_87.hex_77.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT_ne_zero
import Theorems.hex_d9.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iotaPlusAlg_apply
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_f9.hex_04.Thm_GroundTheory_PAdicHodge_ACris_phi_periodT_eq_mul
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_57.Thm_GroundTheory_PAdicHodge_injective_algClToBdR
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
include hζ
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {y x₁ : BCrisPlus ℂ_[p] p} {m : ℕ}
    {β β₁ : PadicAlgCl p}
    (hιy : iotaPlus ℂ_[p] p y = iota ℂ_[p] p (periodT hε) ^ m * algClToBdR p β)
    (hιx₁ : iotaPlus ℂ_[p] p x₁ = algClToBdR p β₁)
    (hφy : (phiPlus ℂ_[p] p)^[m] y = ((p : BCrisPlus ℂ_[p] p) ^ m *
      algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (periodT hε)) ^ m * x₁) :
    aeval β₁ (minpoly ℚ_[p] β) = 0 := by
  obtain ⟨t', ht'⟩ : ∃ t', algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (periodT hε) = t' :=
    ⟨_, rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ, iota ℂ_[p] p (periodT hε) = τ := ⟨_, rfl⟩
  rw [ht'] at hφy
  rw [hτdef] at hιy
  have hτ : iotaPlus ℂ_[p] p t' = τ := by rw [← ht', ← hτdef]; exact iotaPlus_algebraMap _
  obtain ⟨P, hP⟩ : ∃ P, minpoly ℚ_[p] β = P := ⟨_, rfl⟩
  rw [hP]
  obtain ⟨f, hf⟩ : ∃ f, algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) = f := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, homogEval f P y (t' ^ m) = R := ⟨_, rfl⟩

  have hιs : iotaPlus ℂ_[p] p (t' ^ m) = τ ^ m := (map_pow _ _ _).trans (congrArg (· ^ m) hτ)
  have hιR : iotaPlus ℂ_[p] p R = 0 := by
    have e1 : iotaPlus ℂ_[p] p R = homogEval (algebraMap ℚ_[p] 𝔹) P (iotaPlus ℂ_[p] p y)
        (iotaPlus ℂ_[p] p (t' ^ m)) := by
      rw [← hR]
      exact map_homogEval f P y (t' ^ m) (iotaPlus ℂ_[p] p) (algebraMap ℚ_[p] 𝔹)
        (fun q => by rw [← hf]; exact iotaPlus_algebraMap_padic q)
    have e2 : aeval (algClToBdR p β) P = 0 := by
      rw [aeval_algHom_apply, ← hP, minpoly.aeval, map_zero]
    rw [e1, hιy, hιs, homogEval_mul, ← aeval_def, e2, mul_zero]
  have hR0 : R = 0 := iotaPlus_injective (K := ℂ_[p]) (p := p) (hιR.trans (map_zero _).symm)

  obtain ⟨c, hc⟩ : ∃ c, ((p : BCrisPlus ℂ_[p] p) ^ m * t') ^ m = c := ⟨_, rfl⟩
  rw [hc] at hφy
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, phiPlus ℂ_[p] p ^ m = Φ := ⟨_, rfl⟩
  have hΦf : ∀ q, Φ (f q) = f q := fun q => by
    rw [← hΦ, ← hf]
    exact (congrFun (RingHom.coe_pow (phiPlus ℂ_[p] p) m) _).trans
      (iterate_phiPlus_algebraMap_padic m q)
  have hΦy : Φ y = c * x₁ := by
    rw [← hΦ]
    exact (congrFun (RingHom.coe_pow (phiPlus ℂ_[p] p) m) y).trans hφy
  have hφt : (phiPlus ℂ_[p] p)^[m] t' = (p : BCrisPlus ℂ_[p] p) ^ m * t' := by
    rw [← ht']
    exact iterate_map_eq_pow_mul (phiPlus ℂ_[p] p) (map_natCast _ p)
      ((phiPlus_algebraMap _).trans ((congrArg _ (phi_periodT_eq_mul hε)).trans
        (by simp only [map_mul, map_natCast]))) m
  have hΦs : Φ (t' ^ m) = c := by
    rw [← hΦ, ← hc]
    exact (congrFun (RingHom.coe_pow (phiPlus ℂ_[p] p) m) _).trans
      ((iterate_map_pow (phiPlus ℂ_[p] p) m t' m).trans (congrArg (· ^ m) hφt))
  have hΦR : c ^ P.natDegree * P.eval₂ f x₁ = 0 := by
    have e1 : Φ R = homogEval f P (Φ y) (Φ (t' ^ m)) := by
      rw [← hR]
      exact map_homogEval f P y (t' ^ m) Φ f hΦf
    rw [hΦy, hΦs, homogEval_mul, hR0, map_zero] at e1
    exact e1.symm

  have hιc : iotaPlus ℂ_[p] p c ≠ 0 := by
    rw [← hc, map_pow_mul_pow (iotaPlus ℂ_[p] p) (map_natCast _ p) m m t', hτ]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (IsPerfectoidField.isUnit_natCast_p_bDeRhamPlus
      (K := ℂ_[p]) p).ne_zero) (by rw [← hτdef]; exact iota_periodT_ne_zero hε hζ))
  have h1 : iotaPlus ℂ_[p] p (aeval x₁ P) = 0 := by
    rw [aeval_def, hf]
    exact map_eq_zero_of_pow_mul_eq_zero (iotaPlus ℂ_[p] p) hΦR hιc
  have h2 := aeval_algHom_apply (iotaPlusAlg (p := p)) x₁ P
  rw [iotaPlusAlg_apply, iotaPlusAlg_apply, hιx₁, h1, aeval_algHom_apply] at h2
  exact (injective_algClToBdR p) (h2.trans (map_zero _).symm)
end GroundTheory.PAdicHodge.ACris
