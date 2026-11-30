-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:11:25.367932+00:00
-- url     : https://prove2.me/submissions/13666d35-b0e1-4c5c-8c78-a3c3733033d4

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_2b.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EntryAOneParity
import Theorems.hex_28.hex_20.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_ext_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (Y : Pend X) : ∃ (R' : Subring (ea_K Y)) (vp : ea_K Y), vp ^ (p ^ 2 - 1) = (p : ea_K Y) ∧
    Rp p (ea_K Y) vp ≤ R' ∧ (∀ x : ea_K Y, x ∈ R' ∨ x⁻¹ ∈ R') ∧
    ∀ x : Y.Kc, algebraMap Y.Kc (ea_K Y) x ∈ R' ↔ x ∈ Y.Oc := by
  obtain ⟨R', hv, htr⟩ := ea_ext_gen Y.Oc Y.Oc_val (ea_K Y)
  have hn : 0 < p ^ 2 - 1 := by
    have := (Fact.out : p.Prime).two_le
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  obtain ⟨vp, hvp⟩ := IsAlgClosed.exists_pow_nat_eq (p : ea_K Y) hn
  refine ⟨R', vp, hvp, ?_, hv, htr⟩
  unfold Rp
  rw [Subring.closure_le]
  rintro x (⟨y, rfl⟩ | hx)
  · show algebraMap (K0 p) (ea_K Y) (algebraMap (WW p) (K0 p) y) ∈ R'
    rw [IsScalarTower.algebraMap_apply (K0 p) Y.Kc (ea_K Y)]
    exact (htr _).2 (Y.witt_mem_integers_Cp y)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rcases hv x with h | h
    · exact h
    · by_cases h0 : x = 0
      · rw [h0]; exact R'.zero_mem
      have e : x = (p : ea_K Y) * x⁻¹ ^ (p ^ 2 - 1 - 1) := by
        rw [← hvp]
        have : x ^ (p ^ 2 - 1) = x ^ (p ^ 2 - 1 - 1) * x := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [this, inv_pow, mul_comm (x ^ (p ^ 2 - 1 - 1)), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), mul_one]
      show x ∈ R'
      rw [e]
      exact R'.mul_mem (natCast_mem R' p) (R'.pow_mem h _)
end Formalism.MainNotions.FormalGroupSystem.Pf
