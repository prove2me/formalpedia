-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.isLat_powLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:34:56.751174+00:00
-- url     : https://prove2.me/submissions/0b19c316-8d2c-4369-a6e2-440439ffe5a8

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNoEig
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Definitions.hex_7b.hex_13.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ZeroInjectionMemFourthPower
import Theorems.hex_61.hex_78.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_putL_mem
import Theorems.hex_71.hex_c0.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_sum_putL
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
variable {n : Type} [Fintype n]
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
theorem _root_.solution (ΛM : AddSubgroup (n → ℂ)) (h : IsLat ΛM) (N N' : ℕ) : IsLat (Ker.powLat ΛM N N') := by
  obtain ⟨hd, hs⟩ := h
  refine ⟨?_, ?_⟩
  · haveI := hd
    let ψ : Ker.powLat ΛM N N' → (Fin N' × Fin N → ΛM) :=
      fun z k => ⟨fun τ => z.1 τ k.1 k.2, z.2 k.1 k.2⟩
    have hψc : Continuous ψ := by
      apply continuous_pi
      intro k
      apply Continuous.subtype_mk
      apply continuous_pi
      intro τ
      have hc : Continuous (fun z : Ker.powLat ΛM N N' => (z : n → Fin N' → Fin N → ℂ)) :=
        continuous_subtype_val
      have hc1 : Continuous (fun z : Ker.powLat ΛM N N' => (z : n → Fin N' → Fin N → ℂ) τ) :=
        (continuous_apply τ).comp hc
      have hc2 : Continuous (fun z : Ker.powLat ΛM N N' => (z : n → Fin N' → Fin N → ℂ) τ k.1) :=
        (continuous_apply k.1).comp hc1
      exact (continuous_apply k.2).comp hc2
    have hψi : Function.Injective ψ := by
      intro x y hxy
      apply Subtype.ext
      funext τ i j
      have h1 := congrArg (fun f => ((f (i, j) : ΛM) : n → ℂ) τ) hxy
      exact h1
    exact DiscreteTopology.of_continuous_injective hψc hψi
  · rw [eq_top_iff]
    intro z _
    rw [sum_putL N N' z]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : (fun τ => z τ k.1 k.2) ∈ Submodule.span ℝ (ΛM : Set (n → ℂ)) := by
      rw [hs]
      trivial
    have hmap : Submodule.map ((putL n N N' k).restrictScalars ℝ) (Submodule.span ℝ (ΛM : Set (n → ℂ))) ≤
        Submodule.span ℝ (Ker.powLat ΛM N N' : Set _) := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨y, hy, rfl⟩; exact putL_mem ΛM N N' k hy)
    exact hmap ⟨_, hk, rfl⟩
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
