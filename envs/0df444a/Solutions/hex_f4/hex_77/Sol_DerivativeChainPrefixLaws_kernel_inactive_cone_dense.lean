-- Prove2me | solution 1 for DerivativeChainPrefixLaws.kernel_inactive_cone_dense
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:43:29.774288+00:00
-- url     : https://prove2.me/submissions/3d00fc81-a57b-4006-b51e-d14a2a743f36

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DerivativeChainAnalytic_LinearOptimization
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators Topology
open Filter
open DerivativeChainPrefixLaws








theorem solution {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F] (A : (ι → ℝ) →ₗ[ℝ] F) (b : F)
    (p p0 : ι → ℝ) (hp : A p=b) (hp0 : A p0=b) (hpos : ∀ i,0 < p0 i)
    (y : ι → ℝ) : ∃ x : LinearMap.ker A,(x : ι → ℝ)+y ∈ _root_.DerivativeChainPrefixLaws.inactiveCone p := by
  let d : LinearMap.ker A := ⟨p0-p,by simp only [LinearMap.mem_ker,map_sub,hp,hp0,sub_self]⟩
  let M : ℝ := ∑ i,|y i|/p0 i
  refine ⟨M • d,?_⟩
  intro i hi
  have hM : |y i|/p0 i ≤ M := Finset.single_le_sum
    (fun j _ => div_nonneg (abs_nonneg _) (hpos j).le) (Finset.mem_univ i)
  have habs : |y i| ≤ M*p0 i := (div_le_iff₀ (hpos i)).mp hM
  have hneg := le_abs_self (-y i)
  simp only [abs_neg] at hneg
  change 0 ≤ M*(p0 i-p i)+y i
  rw [hi,sub_zero]
  linarith
