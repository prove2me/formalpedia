-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.logClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:44:47.615822+00:00
-- url     : https://prove2.me/submissions/5be63608-30f4-403b-bbdb-fe40e0200313

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatLogClass := by
  intro ℓ _ G _ _ _ M _ _ _ _ _ _ a H γ lg c w0 hlg hadd hH hgen hfix hcH hcγ σ
  obtain ⟨hcc, hcoc⟩ := c.2
  have lg1 : lg 1 = 0 := by
    have := hadd 1 1
    rw [mul_one] at this
    exact (add_eq_left.mp this.symm)
  have c1 : c.1 1 = 0 := by
    have := hcoc 1 1
    rw [mul_one, map_one] at this
    exact (add_eq_left.mp this.symm)
  let S : Subgroup G :=
    { carrier := {σ | lg γ • c.1 σ = lg σ • w0}
      one_mem' := by
        show lg γ • c.1 1 = lg 1 • w0
        rw [lg1, c1, smul_zero, zero_smul]
      mul_mem' := by
        intro x y hx hy
        show lg γ • c.1 (x * y) = lg (x * y) • w0
        have hx' : lg γ • c.1 x = lg x • w0 := hx
        have hy' : lg γ • c.1 y = lg y • w0 := hy
        rw [hcoc, smul_add, hx', ← map_smul, hy', map_smul, hfix, hadd, add_smul]
      inv_mem' := by
        intro x hx
        show lg γ • c.1 x⁻¹ = lg x⁻¹ • w0
        have hx' : lg γ • c.1 x = lg x • w0 := hx
        have e1 : c.1 x⁻¹ + a x⁻¹ (c.1 x) = 0 := by rw [← hcoc, inv_mul_cancel, c1]
        have e2 : lg x⁻¹ + lg x = 0 := by rw [← hadd, inv_mul_cancel, lg1]
        have e3 : lg γ • c.1 x⁻¹ + lg x • w0 = 0 := by
          have := congrArg (fun t => lg γ • t) e1
          simp only [smul_add, smul_zero] at this
          rwa [← map_smul, hx', map_smul, hfix] at this
        have e4 : lg x⁻¹ • w0 + lg x • w0 = 0 := by rw [← add_smul, e2, zero_smul]
        exact add_right_cancel (e3.trans e4.symm) }
  have hS : S = ⊤ := by
    apply hgen S
    · exact isClosed_eq (hcc.const_smul _) (hlg.smul continuous_const)
    · intro h hh
      show lg γ • c.1 h = lg h • w0
      rw [hcH h hh, hH h hh, smul_zero, zero_smul]
    · show lg γ • c.1 γ = lg γ • w0
      rw [hcγ]
  have : σ ∈ S := hS ▸ Subgroup.mem_top σ
  exact this
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
