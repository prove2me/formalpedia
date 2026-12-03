-- Prove2me | solution 1 for Formalism.L2.Col.UnipMod.exists_pow_mem_princLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:27.391833+00:00
-- url     : https://prove2.me/submissions/bdcb1aa7-c584-489d-acd3-6202cd0f2213

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_45.hex_47.Thm_P2M_Formalism_L2_Col_coe_pow__467d697eef11
import Theorems.hex_a8.hex_af.Thm_Formalism_L2_Col_coe_mem_stabEnd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
namespace Formalism.L2.Col
namespace UnipMod
theorem _root_.solution {w : Ideal O} {N : Submodule O V} {γ : V ≃ₗ[E] V}
    {g : ℕ} (hg : g.Prime) (hgw : (g : O) ∈ w) (h : UnipMod w N γ) :
    ∃ a : ℕ, γ ^ g ^ a ∈ princLev w N := by
  obtain ⟨hγ, r, hr⟩ := h
  refine ⟨r, pow_mem hγ _, fun x hx => ?_⟩
  set X : Module.End E V := ((γ : V →ₗ[E] V) : Module.End E V) - 1 with hX
  have hXs : X ∈ stabEnd N := sub_mem (coe_mem_stabEnd hγ) (one_mem _)
  have hle : r ≤ g ^ r := (Nat.lt_pow_self hg.one_lt).le
  have e1 : (((γ ^ g ^ r : V ≃ₗ[E] V) : V →ₗ[E] V) : Module.End E V) = (X + 1) ^ g ^ r := by
    rw [hX, sub_add_cancel, coe_pow']
  have e2 := (Commute.one_right X).add_pow_prime_pow_eq hg r
  set S : Module.End E V := X * 1 * ∑ k ∈ Finset.Ioo 0 (g ^ r),
    X ^ (k - 1) * 1 ^ (g ^ r - k - 1) * ((((g ^ r).choose k / g : ℕ)) : Module.End E V) with hS
  have hSs : S ∈ stabEnd N := by
    refine mul_mem (mul_mem hXs (one_mem _)) (sum_mem fun k _ => ?_)
    exact mul_mem (mul_mem (pow_mem hXs _) (pow_mem (one_mem _) _)) (natCast_mem _ _)
  have e3 : (γ ^ g ^ r) x - x = (X ^ r) ((X ^ (g ^ r - r)) x) + (g : O) • S x := by
    have : (γ ^ g ^ r) x = ((X + 1) ^ g ^ r) x := by rw [← e1]; rfl
    rw [this, e2, one_pow]
    have e4 : X ^ g ^ r = X ^ r * X ^ (g ^ r - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have e5 : (g : Module.End E V) * X * 1 * ∑ k ∈ Finset.Ioo 0 (g ^ r),
        X ^ (k - 1) * 1 ^ (g ^ r - k - 1) * ((((g ^ r).choose k / g : ℕ)) : Module.End E V)
        = (g : Module.End E V) * S := by
      rw [hS]; simp only [mul_assoc]
    rw [e5, e4]
    simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply,
      Module.End.natCast_apply, Nat.cast_smul_eq_nsmul]
    abel
  rw [e3]
  exact add_mem (hr _ (pow_mem hXs _ x hx)) (Submodule.smul_mem_smul hgw (hSs x hx))
end UnipMod
end Formalism.L2.Col
