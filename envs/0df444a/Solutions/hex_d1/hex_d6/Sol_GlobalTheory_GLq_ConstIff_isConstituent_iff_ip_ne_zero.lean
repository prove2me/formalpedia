-- Prove2me | solution 1 for GlobalTheory.GLq.ConstIff.isConstituent_iff_ip_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:51:50.094887+00:00
-- url     : https://prove2.me/submissions/c1d4b9b1-1026-4cbb-a03f-e799d1ff1352

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_69.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_FrobeniusSumFormula
import Definitions.hex_ff.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConstituentHarishChandraRepIffPairingNeZero
import Theorems.hex_03.hex_e8.Thm_PI_SerBridgeGLW_mem_inv_linHom_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ConstIff
open Formalism.IrreducibleCountingLemmas.TYPES
namespace GlobalTheory.GLq.ConstIff
theorem _root_.solution {G : Type} [Group G] [Fintype G] (τ : FDRep ℂ G)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (ρ : Representation ℂ G V) :
    IsConstituent τ ρ ↔ GlobalTheory.GLq.ip (fun x => τ.character x) (fun x => LinearMap.trace ℂ V (ρ x)) ≠ 0 := by
  classical
  let W := FDRep.of ρ
  let H := FDRep.of (Representation.linHom τ.ρ W.ρ)
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have havg := FDRep.average_char_eq_finrank_invariants H
  have hH : ∀ g, H.character g = τ.character g⁻¹ * LinearMap.trace ℂ V (ρ g) := fun g =>
    FDRep.char_linHom τ W g
  have hsum : ∑ x, τ.character x * LinearMap.trace ℂ V (ρ x⁻¹) = ∑ g, H.character g := by
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
    rw [Equiv.inv_apply, hH, inv_inv]
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have key : GlobalTheory.GLq.ip (fun x => τ.character x) (fun x => LinearMap.trace ℂ V (ρ x)) =
      (Module.finrank ℂ (Representation.invariants H.ρ) : ℂ) := by
    rw [← havg, ← hsum, GlobalTheory.GLq.ip, Nat.card_eq_fintype_card]
  rw [key, Ne, Nat.cast_eq_zero, Submodule.finrank_eq_zero, ← Ne, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨φ, hφ, hne⟩
    exact ⟨φ, (PI.SerBridgeGLW.mem_inv_linHom_iff τ.ρ W.ρ φ).mpr hφ, hne⟩
  · rintro ⟨φ, hφ, hne⟩
    exact ⟨φ, (PI.SerBridgeGLW.mem_inv_linHom_iff τ.ρ W.ρ φ).mp hφ, hne⟩
end GlobalTheory.GLq.ConstIff
