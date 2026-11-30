-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.base_case_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:13:10.742765+00:00
-- url     : https://prove2.me/submissions/c6775876-2c4e-45c5-b9e8-e514d0e12208

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA
import Theorems.hex_14.hex_5a.Thm_Formalism_RepresentationBoundsCohomology_N1_base_facts_holds
import Theorems.hex_f4.hex_85.Thm_Formalism_RepresentationBoundsCohomology_N1_invariant_norm_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatBaseA := by
  intro O A A₀ _ _ _ _ _ S B Δ _ _ _ IB hs hΔ hmod hcap hreg
  obtain ⟨hφ, hγ, hw, ⟨r, hr, hQ⟩, ε₀, hε₀, hjX⟩ := hΔ
  choose w hwu hw using hw
  have hX : S.X = S.π := by simp [HidaSetting.X, hs]
  obtain ⟨-, -, -, ⟨t, ht⟩, -, -⟩ := base_facts_holds O A S
  rw [hX] at ht
  have hφπ : S.φ S.π = S.π * S.Q := by have := S.φ_X; rwa [hX] at this
  have hinvQ : ∀ d : Δ, d • IB.j B.Q = IB.j B.Q := (IB.j_range _).2 ⟨_, rfl⟩
  have hinvX : ∀ d : Δ, d • IB.j B.X = IB.j B.X := (IB.j_range _).2 ⟨_, rfl⟩
  have hinvu : ∀ d : Δ, d • algebraMap O A S.u = algebraMap O A S.u :=
    (IB.j_range _).2 ⟨algebraMap O A₀ S.u, IB.j.commutes _⟩
  obtain ⟨-, -, ⟨v, hv, hvinv, hφ'⟩, ⟨t', hγ'⟩⟩ := invariant_norm_holds A Δ (S.φ : A →+* A) (S.γ : A →+* A)
    S.π S.Q r (IB.j B.Q) (algebraMap O A S.u) t w hφ hγ hφπ hwu hw hr hQ hinvQ ht hinvu
  obtain ⟨ε₁, hε₁⟩ := hε₀.exists_right_inv
  have hjε : IB.j ε₀ * IB.j ε₁ = 1 := by rw [← map_mul, hε₁, map_one]
  set Nm : A := ∏ d : Δ, d • S.π with hNm
  have hNX : Nm = IB.j ε₁ * IB.j B.X := by
    rw [hjX]; linear_combination (-Nm) * hjε
  have hφ'' : S.φ Nm = v * Nm * IB.j B.Q ^ Fintype.card Δ := hφ'
  have hγ'' : S.γ Nm = Nm * (algebraMap O A S.u ^ Fintype.card Δ + S.π * t') := hγ'
  obtain ⟨t₁, ht₁⟩ := hmod (IB.j ε₀)
  have ht₁' : S.γ (IB.j ε₀) = IB.j ε₀ + S.π * t₁ := by
    have h0 : S.γ (IB.j ε₀) - IB.j ε₀ = S.X * t₁ := ht₁
    rw [hX] at h0
    linear_combination h0
  constructor
  · obtain ⟨v₀, hv₀⟩ := (IB.j_range v).1 hvinv
    refine ⟨B.φ ε₀ * v₀ * ε₁, IB.j_inj ?_⟩
    rw [IB.j_φ, map_mul, map_mul, map_pow, map_mul, map_mul, hv₀, IB.j_φ]
    conv_lhs => rw [hjX]
    rw [map_mul, hφ'', hNX]
    ring
  · have hγX : ∃ z : A, S.γ (IB.j B.X) =
        IB.j B.X * (algebraMap O A S.u ^ Fintype.card Δ + S.π * z) := by
      refine ⟨(IB.j ε₀ * t' + t₁ * algebraMap O A S.u ^ Fintype.card Δ + t₁ * S.π * t') * IB.j ε₁, ?_⟩
      conv_lhs => rw [hjX]
      rw [map_mul, hγ'', ht₁']
      conv_rhs => rw [hjX]
      linear_combination (-(Nm * S.π * (IB.j ε₀ * t' + t₁ * algebraMap O A S.u ^ Fintype.card Δ
        + t₁ * S.π * t'))) * hjε
    obtain ⟨z, hz⟩ := hγX
    have hinv : ∀ d : Δ, d • (S.π * z) = S.π * z := by
      intro d
      apply sub_eq_zero.1
      apply hreg
      have e1 : d • (S.γ (IB.j B.X)) = S.γ (IB.j B.X) := by rw [← hγ, hinvX d]
      rw [hz, smul_mul', smul_add, smul_pow', hinvu, hinvX d] at e1
      linear_combination e1
    obtain ⟨a', ha', hpa⟩ := hcap z hinv
    obtain ⟨t₀, ht₀⟩ := (IB.j_range a').1 ha'
    refine ⟨t₀, IB.j_inj ?_⟩
    rw [IB.j_γ, map_mul, map_add, map_mul, ht₀, IB.j.commutes, map_pow, hz, hpa]
end Formalism.RepresentationBoundsCohomology.JN
