-- Prove2me | solution 1 for PI.XgCTieBrWork.Chars.absIrr_isIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:18.137714+00:00
-- url     : https://prove2.me/submissions/9056442a-6eea-4cd0-82c5-e9f53a70dc10

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
import Theorems.hex_33.hex_31.Thm_PI_XgCTieBrWork_Chars_trace_toGL
import Theorems.hex_3c.hex_73.Thm_PI_XgCTieBrWork_Chars_trace_map
import Theorems.hex_b4.hex_d3.Thm_PI_XgCTieBrWork_Chars_star_trace_inv
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b0.hex_67.Thm_Formalism_L2_Col_gx_orth
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
open PI PI.XgCTieBrWork PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]
namespace PI.XgCTieBrWork.Chars
theorem _root_.solution [Fintype G] {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ) {χ : G → K}
    (hχ : Formalism.L2.DIV.IsAbsIrrChar χ) : Formalism.L2.NT.IsIrrChar (fun x => σ (χ x)) := by
  classical
  obtain ⟨n, ρ, hρ, hch⟩ := hχ
  letI : Algebra K ℂ := σ.toAlgebra
  let τ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  have hτ : ∀ a : K, τ (algebraMap K _ a) = σ a := fun a => by rw [τ.commutes]; rfl
  haveI : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let ρc : G →* GL (Fin n) ℂ := (Matrix.GeneralLinearGroup.map τ.toRingHom).comp (toGL ρ)
  have htr : ∀ x, σ (χ x) = Matrix.trace ((ρc x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    intro x
    have e1 : ((ρc x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        ((toGL ρ x : GL (Fin n) _) : Matrix (Fin n) (Fin n) _).map τ.toRingHom := rfl
    rw [e1, trace_map, trace_toGL, hch x]
    exact (hτ _).symm
  refine ⟨⟨n, ρc, htr⟩, ?_⟩
  have hstar : ∀ x, star (σ (χ x)) = σ (χ x⁻¹) := fun x => by rw [htr, htr, star_trace_inv]
  show ∑ x, σ (χ x) * star (σ (χ x)) = _
  simp_rw [hstar]
  have horth := Formalism.L2.Col.gx_orth (G := G) (k := AlgebraicClosure K) ⟨n, ρ, hρ, rfl⟩ ⟨n, ρ, hρ, rfl⟩
  rw [if_pos rfl] at horth
  have hne : (Nat.card G : AlgebraicClosure K) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [inv_mul_eq_one₀ hne] at horth
  have := congrArg τ horth
  simp only [map_sum, map_mul, map_natCast, hch, hτ] at this
  rw [← this, Nat.card_eq_fintype_card]
end PI.XgCTieBrWork.Chars
