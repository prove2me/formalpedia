-- Prove2me | solution 1 for ClassNumberFormula.residue_of_factorization
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T07:39:44.518027+00:00
-- url     : https://prove2.me/submissions/95dd373f-ee7c-47e3-8178-1462d4cb1bad

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField Filter Topology

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ))
    (hne : χ ≠ 1)
    (hfact : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta K s) (𝓝[>] 1)
      (𝓝 (χ.LFunction 1)) := by
  have hζ : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta s) (𝓝[>] 1) (𝓝 1) := by
    have hmap : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (fun s hs => by
          rw [Set.mem_compl_singleton_iff]
          exact_mod_cast (ne_of_gt (Set.mem_Ioi.mp hs)))
    exact riemannZeta_residue_one.comp hmap
  have hL : Tendsto (fun s : ℝ => χ.LFunction (s : ℂ)) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    have hc : Continuous χ.LFunction :=
      (DirichletCharacter.differentiable_LFunction hne).continuous
    exact (hc.tendsto 1).comp (Complex.continuous_ofReal.tendsto 1) |>.mono_left
      nhdsWithin_le_nhds
  have heq :
      (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta s * χ.LFunction s) =ᶠ[𝓝[>] 1]
        (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta K s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < (s : ℂ).re := by
      simpa [Complex.ofReal_re] using hs
    rw [hfact s hs']
    ring
  simpa [one_mul] using (hζ.mul hL).congr' heq
