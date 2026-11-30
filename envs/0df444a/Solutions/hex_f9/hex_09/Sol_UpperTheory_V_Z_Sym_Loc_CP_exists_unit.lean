-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:30:35.195124+00:00
-- url     : https://prove2.me/submissions/3e4979f8-7d73-4902-9871-92b07a6cfd5d

import Definitions.hex_47.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_EvenOfNorm
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Theorems.hex_3c.hex_c7.Thm_UpperTheory_V_Z_Sym_Loc_CP_exists_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open IsLocalRing
variable {O K V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {B : V →ₗ[K] V →ₗ[K] K} {S : Submodule O V}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L : IsLoc O Δ) (hB : ∀ x y, B x y = B y x) (hf : S.FG) (hd : ∀ y, y ∈ S ↔ ∀ x ∈ S, B x y ∈ (algebraMap O K).range)
    (P : V →ₗ[K] V) (hP : ∀ x ∈ S, P x ∈ S) (hPP : ∀ x, P (P x) = P x) (hadj : ∀ x y, B x (P y) = B (P x) (P y)) (h0 : P ≠ 0) :
    ∃ v ∈ S, P v = v ∧ ∃ u : Oˣ, B v v = algebraMap O K u := by
  haveI := L.frac
  by_contra hn
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hp' : algebraMap O K p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hp.ne_zero
  have h1 : ∀ v ∈ S, ∃ a : O, B (P v) (P v) = algebraMap O K (p * a) := fun v hv => by
    obtain ⟨a, ha⟩ := (hd _).1 (hP v hv) _ (hP v hv)
    have : a ∈ maximalIdeal O := fun hu => hn ⟨P v, hP v hv, hPP v, hu.unit, ha.symm⟩
    rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at this
    obtain ⟨b, rfl⟩ := this
    exact ⟨b, ha.symm⟩
  obtain ⟨i, hi⟩ := L.two.exists_right_inv
  have hi' : (2 : K) * algebraMap O K i = 1 := by rw [← map_ofNat (algebraMap O K) 2, ← map_mul, hi, map_one]
  have h2 : ∀ v ∈ S, (algebraMap O K p)⁻¹ • P v ∈ S := fun v hv => (hd _).2 fun w hw => by
    obtain ⟨a, ha⟩ := h1 v hv
    obtain ⟨b, hb⟩ := h1 w hw
    obtain ⟨c, hc⟩ := h1 (v + w) (add_mem hv hw)
    simp only [map_add, LinearMap.add_apply, map_mul] at ha hb hc
    refine ⟨i * (c - a - b), ?_⟩
    rw [map_smul, hadj, smul_eq_mul, map_mul, map_sub, map_sub]
    rw [hB (P v) (P w)] at hc
    field_simp
    linear_combination (-algebraMap O K i) * hc + algebraMap O K i * ha + algebraMap O K i * hb + B (P w) (P v) * hi'
  have h3 : S.map (P.restrictScalars O) = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal O) _ (hf.map _) ?_ (maximalIdeal_le_jacobson _)
    rintro _ ⟨v, hv, rfl⟩
    have : (P.restrictScalars O) v = p • (P.restrictScalars O) ((algebraMap O K p)⁻¹ • P v) := by
      simp only [LinearMap.restrictScalars_apply, map_smul, hPP]
      rw [← algebraMap_smul K p, smul_smul, mul_inv_cancel₀ hp', one_smul]
    rw [this]
    exact Submodule.smul_mem_smul hp.not_isUnit ⟨_, h2 v hv, rfl⟩
  refine h0 (LinearMap.ext fun y => ?_)
  obtain ⟨k, hk, hy⟩ := exists_smul_mem L hf hd y
  have : P (k • y) = 0 := (Submodule.eq_bot_iff _).1 h3 _ ⟨_, hy, rfl⟩
  rw [map_smul] at this
  exact (smul_eq_zero.1 this).resolve_left hk
end UpperTheory.V.Z.Sym.Loc.CP
