-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base.ptsIntegral_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:25:17.597172+00:00
-- url     : https://prove2.me/submissions/452b29a1-6244-4aad-a151-4bdea8f7ce4f

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_07.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassFibreDegree
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_9d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainUnitLogIntegral
import Theorems.hex_70.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_Base_ptsIntegral_bot
import Theorems.hex_06.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_Base_pPart_eq_bot
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type) [Fintype K] [DecidableEq K]
    (II : IntersectionSystem), IsFullIntersectionSystem II → ∀ k₀ : K, (∀ a : K, a = k₀) →
    ∀ j : K → FlBlock Ψ N, IsChain j →
      ptsIntegral (PPart j) (pot fun _ : Fin (N - 1) => unitLine j k₀) (fun _ => 1) = 1 := by
  intro Ψ _ _ N K _ _ II hII k₀ hk j hj
  obtain ⟨τ, h, rfl⟩ : ∃ (τ : Ψ) (h : 0 < N - 1), j = fun _ => ((τ, ⟨0, h⟩) : FlBlock Ψ N) := by
    have h : 0 < N - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (j k₀).2.2
    refine ⟨(j k₀).1, h, ?_⟩
    obtain ⟨k, hk'⟩ := hj.down k₀ ((j k₀).1, ⟨0, h⟩) rfl (Nat.zero_le _)
    funext a
    rw [hk k] at hk'
    rw [hk a]
    exact hk'
  have hN : N - 1 + 1 = N := by omega
  rw [pPart_eq_bot τ h k₀ hk]
  refine ptsIntegral_bot II hII.1 k₀ hk (n := N - 1)
    ((incrOne N).trans (finCongr hN.symm)) _ (FlagHeightMultilinear.isSmoothHerm_fsHerm _) ?_
  simp [unitLine, fsHerm]
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.Base
