-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.pivot_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:16.011026+00:00
-- url     : https://prove2.me/submissions/6b2186e6-44dc-4f01-839e-9d19a1065738

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
import Theorems.hex_7f.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_quad_gramOf
import Theorems.hex_8f.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_single_quad
import Theorems.hex_de.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_neg_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
theorem _root_.solution (d : Fin N → ℝ) (g c : Matrix (Fin N) (Fin N) ℂ) (n : ℕ)
    (hneg : (-gramHead d n g).PosDef) (hc : c.BlockTriangular id) (hcu : IsUnit c.det)
    (k : Fin N) (hk : (k : ℕ) < n) : (gramOf d (g * c) k k).re < 0 := by
  have hy : c *ᵥ (Pi.single k 1 : Fin N → ℂ) ≠ 0 := by
    intro h
    have h1 : c⁻¹ *ᵥ (c *ᵥ (Pi.single k 1 : Fin N → ℂ)) = Pi.single k 1 := by
      rw [mulVec_mulVec, nonsing_inv_mul c hcu, one_mulVec]
    rw [h, mulVec_zero] at h1
    have := congrFun h1 k
    simp at this
  have hs : ∀ a : Fin N, n ≤ (a : ℕ) → (c *ᵥ (Pi.single k 1 : Fin N → ℂ)) a = 0 := by
    intro a ha
    have hka : k < a := Fin.lt_def.2 (by omega)
    have := hc (i := a) (j := k) hka
    simpa using this
  have h := neg_quad d g n hneg _ hy hs
  have e1 := single_quad (gramOf d (g * c)) k
  rw [quad_gramOf] at e1
  have e2 := quad_gramOf d g (c *ᵥ (Pi.single k 1 : Fin N → ℂ))
  have e3 : g *ᵥ (c *ᵥ (Pi.single k 1 : Fin N → ℂ)) = (g * c) *ᵥ Pi.single k 1 :=
    mulVec_mulVec _ _ _
  rw [e3, e1] at e2
  rwa [e2] at h
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
