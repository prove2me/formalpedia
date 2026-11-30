-- Prove2me | solution 1 for GlobalTheory.IotaDet.charpoly_action_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:10:47.541248+00:00
-- url     : https://prove2.me/submissions/e999aae3-83e0-416d-b8dc-3c18687ef3f9

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_d3.hex_a0.Thm_GlobalTheory_FibreCharpoly_charpoly_lsmul_eq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (a : Λ),
    (minpoly ℤ_[p] a).natDegree = Module.finrank ℤ_[p] Λ →
    ∀ (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N →
    ∀ (ρ : Λ →ₐ[ℤ_[p]] Matrix (Fin h) (Fin h) ℤ_[p]), (ρ a).charpoly = minpoly ℤ_[p] a ^ N := by
  intro p _ Λ _ _ _ _ _ _ a hdeg N h hh ρ
  have hint : IsIntegral ℤ_[p] a := IsIntegral.of_finite _ a
  have h1 : LinearMap.charpoly (LinearMap.mulLeft ℤ_[p] a) = minpoly ℤ_[p] a := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (LinearMap.charpoly_monic _) (minpoly.isIntegrallyClosed_dvd hint ?_)
      (by rw [LinearMap.charpoly_natDegree, hdeg])
    have e := LinearMap.aeval_self_charpoly (LinearMap.mulLeft ℤ_[p] a)
    have e2 := Polynomial.aeval_algHom_apply (Algebra.lmul ℤ_[p] Λ) a
      (LinearMap.charpoly (LinearMap.mulLeft ℤ_[p] a))
    have e3 : Algebra.lmul ℤ_[p] Λ a = LinearMap.mulLeft ℤ_[p] a := rfl
    rw [e3, e] at e2
    exact Algebra.lmul_injective (by rw [← e2, map_zero])
  let r : Λ →ₐ[ℤ_[p]] Module.End ℤ_[p] (Fin h → ℤ_[p]) := Matrix.toLinAlgEquiv'.toAlgHom.comp ρ
  letI : Module Λ (Fin h → ℤ_[p]) := Module.compHom _ r.toRingHom
  have hs : ∀ (b : Λ) (x : Fin h → ℤ_[p]), b • x = r b x := fun _ _ => rfl
  haveI : IsScalarTower ℤ_[p] Λ (Fin h → ℤ_[p]) := ⟨fun c b x => by
    rw [hs, hs, map_smul, LinearMap.smul_apply]⟩
  haveI : Module.Finite Λ (Fin h → ℤ_[p]) := Module.Finite.of_restrictScalars_finite ℤ_[p] _ _
  haveI : Module.IsTorsionFree Λ (Fin h → ℤ_[p]) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun b x hbx => ?_
    by_cases hb : b = 0
    · exact Or.inl hb
    obtain ⟨c, hc, d, hd⟩ := (IsIntegral.of_finite ℤ_[p] b).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hb)
    have : c • x = 0 := by
      rw [← algebraMap_smul Λ, hd, mul_comm, mul_smul, hbx, smul_zero]
    exact Or.inr ((smul_eq_zero.1 this).resolve_left hc)
  have hN : Module.finrank Λ (Fin h → ℤ_[p]) = N := by
    have e := Module.finrank_mul_finrank ℤ_[p] Λ (Fin h → ℤ_[p])
    rw [Module.finrank_fin_fun] at e
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (e.trans hh)
  have e := GlobalTheory.FibreCharpoly.charpoly_lsmul_eq_pow ℤ_[p] Λ (Fin h → ℤ_[p])
    (Module.finBasisOfFinrankEq Λ _ hN) a
  rw [h1] at e
  rw [← e, ← Matrix.charpoly_toLin']
  rfl
end GlobalTheory.IotaDet
