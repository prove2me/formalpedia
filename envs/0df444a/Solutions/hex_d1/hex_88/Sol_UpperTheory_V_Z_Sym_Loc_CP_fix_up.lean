-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.fix_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:55:03.660063+00:00
-- url     : https://prove2.me/submissions/aaae2879-8e1e-4813-8f80-e976d465d976

import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_c1.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_OmegaStar
import Theorems.hex_ef.hex_82.Thm_UpperTheory_V_Z_Sym_Loc_CP_mkL_surj
import Theorems.hex_63.hex_98.Thm_UpperTheory_V_Z_Sym_Loc_CP_herm_mkL
import Theorems.hex_65.hex_9c.Thm_UpperTheory_V_Z_Sym_Loc_CP_semi_mkL
import Theorems.hex_a5.hex_38.Thm_UpperTheory_V_Z_Sym_Loc_CP_mem_up
import Theorems.hex_d2.hex_b9.Thm_UpperTheory_V_Z_Sym_Loc_CP_poly_mem
import Theorems.hex_19.hex_97.Thm_UpperTheory_V_Z_Sym_Loc_CP_poly_Mu
import Theorems.hex_c5.hex_fa.Thm_UpperTheory_V_Z_Sym_Loc_CP_u_norm
import Theorems.hex_32.hex_cc.Thm_UpperTheory_V_Z_Sym_Loc_CP_Mu_Mu
import Theorems.hex_d7.hex_f6.Thm_UpperTheory_V_Z_Sym_Loc_CP_Mu_one
import Theorems.hex_7e.hex_78.Thm_UpperTheory_V_Z_Sym_Loc_CP_omega_star
import Theorems.hex_d3.hex_67.Thm_UpperTheory_V_Z_Sym_Loc_descent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {c t σ : K} {ε : Oˣ} {r : O}
private theorem exists_finset_up_span_eq_span (σ : K) (s : Finset (K × Etau K τ)) :
    ∃ t : Finset (Sp Δ τ), up Δ σ (Submodule.span O (s : Set (K × Etau K τ)) : Set (K × Etau K τ)) =
      ↑(Submodule.span O (t : Set (Sp Δ τ))) := by
  set M := Submodule.span O (s : Set (K × Etau K τ))
  have hM : M.FG := ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := (hM.prod hM).map ((mkL Δ σ).restrictScalars O)
  refine ⟨t, ?_⟩
  rw [ht]
  ext x
  simp only [up, Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_map, Submodule.mem_prod,
    LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨v, hv, w, hw, rfl⟩
    exact ⟨(v, w), ⟨hv, hw⟩, rfl⟩
  · rintro ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    exact ⟨v, hv, w, hw, rfl⟩
private theorem mu_image_eq_of_mu_omega_image_eq {M : Submodule O (K × Etau K τ)} {q : O} (h1 : IsUnit q) (h2 : IsUnit (2 + q))
    (hq : algebraMap O K q ^ 2 = 2 + τ) (hN : Mu ω '' (M : Set (K × Etau K τ)) = M) :
    Mu ((algebraMap O K q)⁻¹ • (1 + ω)) '' (M : Set (K × Etau K τ)) = M := by
  have hq1 : algebraMap O K q ≠ 0 := (h1.map (algebraMap O K)).ne_zero
  have hq2 : 2 + algebraMap O K q ≠ 0 := by
    have := (h2.map (algebraMap O K)).ne_zero
    rwa [map_add, map_ofNat] at this
  have hω : ∀ x ∈ M, Mu ω x ∈ M := by
    intro x hx
    have : Mu ω x ∈ Mu ω '' (M : Set (K × Etau K τ)) := ⟨x, hx, rfl⟩
    rwa [hN] at this
  have hω' : ∀ x ∈ M, Mu (star ω) x ∈ M := by
    intro x hx
    have : x ∈ (M : Set (K × Etau K τ)) := hx
    rw [← hN] at this
    obtain ⟨y, hy, rfl⟩ := this
    rw [Mu_Mu, mul_comm, omega_star, Mu_one]
    exact hy
  have key : ∀ a : Etau K τ, (a = ω ∨ a = star ω) → (∀ x ∈ M, Mu a x ∈ M) →
      ∀ x ∈ M, Mu ((algebraMap O K q)⁻¹ • (1 + a)) x ∈ M := by
    intro a ha hM x hx
    rw [poly_Mu hq1 hq2 hq ha x]
    exact poly_mem M (Mu a) hM h1 h2 hx
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact key ω (Or.inl rfl) hω y hy
  · intro hx
    refine ⟨Mu ((algebraMap O K q)⁻¹ • (1 + star ω)) x, key (star ω) (Or.inr rfl) hω' x hx, ?_⟩
    rw [Mu_Mu, u_norm hq1 hq, Mu_one]
end UpperTheory.V.Z.Sym.Loc.CP
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {c t σ : K} {ε : Oˣ} {r : O}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution (L : IsLoc O Δ) (hσ : Δ * σ ^ 2 = algebraMap O K ε) (h1 : IsUnit r) (h2 : IsUnit (2 + r)) (hr : algebraMap O K r ^ 2 = 2 + τ)
    {S : Set (K × Etau K τ)} (hS : Uni O c t S) (hN : Mu ω '' S = S) :
    IsFix O c (ofE Δ ((algebraMap O K r)⁻¹ • (1 + ω))) (t • (1 : EL Δ τ)) (up Δ σ S) := by
  obtain ⟨s, hs⟩ := hS.fg
  subst hs
  set M := Submodule.span O (s : Set (K × Etau K τ))
  have hε : algebraMap O K ε ≠ 0 := (ε.isUnit.map (algebraMap O K)).ne_zero
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    exact hε (by rw [← hσ]; ring)
  have hst := mu_image_eq_of_mu_omega_image_eq h1 h2 hr hN
  refine ⟨exists_finset_up_span_eq_span σ s, ?_, ?_⟩
  · intro y
    obtain ⟨v, w, rfl⟩ := mkL_surj hσ0 y
    rw [mem_up hσ0]
    constructor
    · rintro ⟨hv, hw⟩ x ⟨v', hv', w', hw', rfl⟩
      rw [herm_mkL, (descent O K Δ L σ ε hσ _).1]
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha⟩ := (hS.dual v).1 hv v' hv'
        obtain ⟨b, hb⟩ := (hS.dual w).1 hw w' hw'
        exact ⟨a - ε * b, by rw [map_sub, map_mul, ha, hb, hσ]⟩
      · obtain ⟨a, ha⟩ := (hS.dual v).1 hv w' hw'
        obtain ⟨b, hb⟩ := (hS.dual w).1 hw v' hv'
        exact ⟨a - b, by rw [map_sub, ha, hb]⟩
    · intro h
      have h0 : (0 : K × Etau K τ) ∈ (M : Set (K × Etau K τ)) := M.zero_mem
      refine ⟨(hS.dual v).2 fun v' hv' => ?_, (hS.dual w).2 fun w' hw' => ?_⟩
      · have key := h _ ⟨v', hv', 0, h0, rfl⟩
        rw [herm_mkL, (descent O K Δ L σ ε hσ _).1] at key
        simpa using key.1
      · have key := h _ ⟨0, h0, w', hw', rfl⟩
        rw [herm_mkL, (descent O K Δ L σ ε hσ _).1] at key
        obtain ⟨a, ha⟩ := key.1
        simp only [map_zero, LinearMap.zero_apply, zero_sub] at ha
        rw [hσ] at ha
        refine ⟨-(↑ε⁻¹ * a), ?_⟩
        rw [map_neg, map_mul, map_units_inv, ha]
        field_simp
  · ext z
    constructor
    · rintro ⟨x, ⟨v, hv, w, hw, rfl⟩, rfl⟩
      rw [semi_mkL]
      refine ⟨_, ?_, _, ?_, rfl⟩
      · rw [← hst]
        exact ⟨v, hv, rfl⟩
      · have : Mu ((algebraMap O K r)⁻¹ • (1 + ω)) w ∈ (M : Set (K × Etau K τ)) := by
          rw [← hst]
          exact ⟨w, hw, rfl⟩
        exact M.neg_mem this
    · rintro ⟨v, hv, w, hw, rfl⟩
      obtain ⟨v', hv', rfl⟩ : v ∈ Mu ((algebraMap O K r)⁻¹ • (1 + ω)) '' (M : Set (K × Etau K τ)) := by
        rw [hst]
        exact hv
      obtain ⟨w', hw', rfl⟩ : w ∈ Mu ((algebraMap O K r)⁻¹ • (1 + ω)) '' (M : Set (K × Etau K τ)) := by
        rw [hst]
        exact hw
      refine ⟨mkL Δ σ (v', -w'), ⟨v', hv', -w', M.neg_mem hw', rfl⟩, ?_⟩
      rw [semi_mkL]
      congr 2
      ext <;> simp [Mu]
end UpperTheory.V.Z.Sym.Loc.CP
