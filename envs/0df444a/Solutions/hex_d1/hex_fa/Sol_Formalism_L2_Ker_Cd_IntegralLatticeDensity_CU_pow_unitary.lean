-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.CU.pow_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:08.1965+00:00
-- url     : https://prove2.me/submissions/fb777e4f-bf7f-444f-a0ad-2903f770523d

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_0f.hex_be.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThIndep
import Theorems.hex_09.hex_e3.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_de.hex_33.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_cS_pow
import Theorems.hex_e7.hex_ae.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_cS_span
import Theorems.hex_b2.hex_24.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_span_singleton_mul_span_singleton_host
import Theorems.hex_ca.hex_ea.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_normOne_ideal_iff_mul_conj
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.CU
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
variable (D : Car)
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.CU
theorem _root_.solution {𝔞 : IdE D} (ha : N1 D 𝔞) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ z : D.host.E, z * D.host.conj z = 1 ∧
      𝔞 ^ k = Submodule.span (𝓞 D.host.E) {z} := by
  have hm := (normOne_ideal_iff_mul_conj D 𝔞).mp ha
  have hm' : cS D 𝔞 * 𝔞 = 1 := by rw [mul_comm]; exact hm
  have hfa : IsFractional (nonZeroDivisors (𝓞 D.host.E)) 𝔞 :=
    FractionalIdeal.isFractional_of_fg (Submodule.fg_of_isUnit ⟨⟨𝔞, cS D 𝔞, hm, hm'⟩, rfl⟩)
  have hfb : IsFractional (nonZeroDivisors (𝓞 D.host.E)) (cS D 𝔞) :=
    FractionalIdeal.isFractional_of_fg (Submodule.fg_of_isUnit ⟨⟨cS D 𝔞, 𝔞, hm', hm⟩, rfl⟩)
  let I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E := ⟨𝔞, hfa⟩
  let J : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E := ⟨cS D 𝔞, hfb⟩
  have hIJ : I * J = 1 := by
    apply FractionalIdeal.coeToSubmodule_injective
    show ((I * J : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) : Submodule (𝓞 D.host.E) D.host.E) =
      ((1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) : Submodule (𝓞 D.host.E) D.host.E)
    rw [FractionalIdeal.coe_mul, FractionalIdeal.coe_one]; exact hm
  have hJI : J * I = 1 := by rw [mul_comm]; exact hIJ
  let u : (FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E)ˣ := ⟨I, J, hIJ, hJI⟩
  set h := Fintype.card (ClassGroup (𝓞 D.host.E))
  have hpos : 0 < h := Fintype.card_pos
  have hcl : ClassGroup.mk (K := D.host.E) (u ^ h) = 1 := by rw [map_pow, pow_card_eq_one]
  rw [ClassGroup.mk_eq_one_iff] at hcl
  obtain ⟨β, hβ⟩ := hcl.principal
  have hah : 𝔞 ^ h = Submodule.span (𝓞 D.host.E) {β} := by
    rw [← hβ, Units.val_pow_eq_pow_val, FractionalIdeal.coe_pow]
    rfl
  have hbh : cS D 𝔞 ^ h = Submodule.span (𝓞 D.host.E) {D.host.conj β} := by
    rw [← cS_pow, hah, cS_span]
  have hone : Submodule.span (𝓞 D.host.E) {β * D.host.conj β} = 1 := by
    rw [← span_singleton_mul_span_singleton_host D, ← hah, ← hbh, ← mul_pow, hm, one_pow]
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_mul, Submodule.span_singleton_eq_bot.mpr rfl] at hone
    have : (1 : D.host.E) ∈ (1 : IdE D) := Submodule.one_le.mp le_rfl
    rw [← hone] at this
    exact one_ne_zero ((Submodule.mem_bot _).mp this)
  have hβc0 : D.host.conj β ≠ 0 := by
    intro h0; apply hβ0; rw [← conj_conj D β, h0, map_zero]
  have hinv : Submodule.span (𝓞 D.host.E) {(β * D.host.conj β)⁻¹} = 1 := by
    have h2 : Submodule.span (𝓞 D.host.E) {(β * D.host.conj β)⁻¹} *
        Submodule.span (𝓞 D.host.E) {β * D.host.conj β} = 1 := by
      rw [span_singleton_mul_span_singleton_host D, inv_mul_cancel₀ (mul_ne_zero hβ0 hβc0),
        ← Submodule.one_eq_span]
    rwa [hone, mul_one] at h2
  refine ⟨2 * h, by omega, β / D.host.conj β, ?_, ?_⟩
  · rw [map_div₀, conj_conj]
    field_simp
  · have e : β / D.host.conj β = (β * β) * (β * D.host.conj β)⁻¹ := by
      field_simp
    rw [e, ← span_singleton_mul_span_singleton_host D, hinv, mul_one,
      ← span_singleton_mul_span_singleton_host D, ← hah, two_mul, pow_add]
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.CU
