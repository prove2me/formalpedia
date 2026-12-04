-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.HW.cdom_of_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:20:58.854941+00:00
-- url     : https://prove2.me/submissions/d12e5a27-96a3-4f85-ab8f-993e2a609362

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.HW
variable {k : ℕ} {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
namespace Formalism.L2.SG.Pf.IdBlocks2.HW
theorem _root_.solution {u u' : Fin k → ℝ} {σ : Matrix (Fin k) (Fin k) ℂ → (V →L[ℂ] V)}
    {σ' : Matrix (Fin k) (Fin k) ℂ → (V' →L[ℂ] V')} (hσ : IsHCTypeU k u σ) (hσ' : IsHCTypeU k u' σ')
    (N : V' →ₗ[ℂ] V) (hN : ∀ g ∈ Formalism.REAL.Kset (allPos k), ∀ x, N (σ' g x) = σ g (N x)) (hN0 : N ≠ 0) :
    CDom (allPos k) (Formalism.QuantumDeterminants.lowK (allPos k) u') (Formalism.QuantumDeterminants.lowK (allPos k) u) := by
  obtain ⟨_, _, _, _, _, hirr', ⟨v', _, hv'0, hv'w⟩, _⟩ := hσ'
  obtain ⟨_, _, _, _, _, _, _, hdom⟩ := hσ
  have hstab : IsKStableOn (allPos k) σ' (LinearMap.ker N) := by
    intro g hg v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hN g hg v, hv, map_zero]
  have hker : LinearMap.ker N = ⊥ := by
    rcases hirr' (LinearMap.ker N) le_top hstab with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hN0
  have hNv : N v' ≠ 0 := by
    intro h0
    apply hv'0
    have hm : v' ∈ LinearMap.ker N := LinearMap.mem_ker.mpr h0
    rw [hker] at hm
    exact (Submodule.mem_bot ℂ).mp hm
  refine hdom _ (N v') Submodule.mem_top hNv ?_
  intro θ hθ
  rw [← hN _ hθ v', hv'w θ hθ, map_smul]
end Formalism.L2.SG.Pf.IdBlocks2.HW
