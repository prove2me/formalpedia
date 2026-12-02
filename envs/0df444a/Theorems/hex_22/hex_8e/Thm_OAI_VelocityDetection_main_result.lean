-- Prove2me | Theorems.hex_22.hex_8e.Thm_OAI_VelocityDetection_main_result
-- name    : OAI.VelocityDetection.main_result
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T09:09:39.646271+00:00
-- url     : https://prove2.me/theorems/228e0a9e-6cca-5e9a-a829-1f17b11e845a
-- title:
--   Theorem 1.1 — velocity-field detection of halting
-- statement:
--   OpenAI, p. 2: “**Theorem 1.1.** For each positive computable $\nu$, a machine and a finite input effectively determine each of the following two forces. 1. On $\mathbb{T}^3$, a smooth force has a unique global smooth solution in the torus class above, with pressure zero, for which (2) holds exactly when the machine halts. The force is supported in $K \times \mathbb{T}$ for a compact $K \subset (0, 1)^2$ independent of time. Its derivatives are bounded on every finite time interval; their bounds may grow with that interval. 2. On $\mathbb{R}^2 \times \mathbb{T}$, a smooth force and all its mixed derivatives are globally bounded. On each finite time interval its horizontal support is compact. It has a unique global smooth solution in (4), with pressure zero and integrable nonnegative third component. Event (3) holds exactly when the machine halts. The sets and thresholds in both observations are independent of the machine and input. The compact set $K$ in the first construction may depend on that instance, but is independent of time. Both force prescriptions install all the required local instructions, without executing the selected computation.”
--
--   **The statement.** There is a natural number $B > 0$ with $|\chi''(s)| \le B$ for all real $s$, where $\chi$ is `SmoothBump.profile`, such that for every computable real $\nu > 0$, all $b, N \ge 1$, every Post–Turing machine $M$ (`Turing.TM0.Machine`) with $b$ symbols, blank $0$, and $N$ states, and every word $w$, there are two families of forces $F^{\mathrm{tor}}(\nu', t, x)$ and $F^{\mathrm{cyl}}(\nu', t, x)$ on $\mathbb{R}^3$ such that:
--
--   - both are represented, in the torus and the cylinder sense (`Effective.MachineRecipe.Program.Represents`), by the program `compile B M w`;
--   - **torus.** $F^{\mathrm{tor}}(\nu)$ is $C^\infty$ in $(t, x)$ and has integer periods in $x$; there is a compact $K$ inside $(0, 1)^2$ such that the force vanishes when $(x_1, x_2)$ is not congruent modulo $\mathbb{Z}^2$ to a point of $K$; each derivative is bounded on $[0, T] \times \mathbb{R}^3$. There is a smooth $u$ which, with pressure $0$, lies in the torus class `TorusClass.ComparisonClass` and solves `NavierStokes` with viscosity $\nu$ and force $F^{\mathrm{tor}}(\nu)$, such that $u_3(t, x) > 1/2$ for some $t \ge 0$ and some $x$ with $1/32 < x_2 < 1/8$ if and only if $M$ halts on $w$;
--   - **cylinder.** $F^{\mathrm{cyl}}(\nu)$ is $C^\infty$, each derivative is bounded over all of $\mathbb{R} \times \mathbb{R}^3$, it does not depend on $x_3$, and for each $T$ it vanishes on $[0, T]$ outside a compact set in $(x_1, x_2)$. There is a smooth $u$ which, with pressure $0$, lies in the class `Cylinder.ComparisonClass` on $\mathbb{R}^2 \times \mathbb{R}$ (periodic in $x_3$ with period $1$) and solves the equations, with $u_3 \ge 0$ and $u_3(t, \cdot)$ integrable over $\mathbb{R}^2 \times (0, 1]$ for $t \ge 0$, such that $\int_{\{x_2 > 0\} \times (0, 1]} u_3(t, x)\,dx > 1/2$ for some $t \ge 0$ if and only if $M$ halts on $w$;
--   - **uniqueness**, in both cases: every velocity and pressure in the same class solving the same system with the same force satisfies $v = u$ and $p = 0$ for all $t \ge 0$.
--
--   The equations (`NavierStokes`) are imposed for $t \ge 0$ with a one-sided time derivative at $0$ and zero initial velocity.
--
--   **Formalization note.** The statement is OpenAI's comparator statement, unchanged. Where it differs from the printed theorem:
--
--   - *Which forces.* The forces are tied to a fixed program. The definitions `Def_VelocityDetectionPrograms` write out, from $B$, $M$ and $w$ alone, formulas for the force and its derivatives, and the statement requires $F^{\mathrm{tor}}$ and $F^{\mathrm{cyl}}$ to be represented by them for all $\nu' > 0$. Those formulas differ from the paper's: the plane construction keeps the shape of (25)–(31) but replaces the compiled table by a history number, which changes the addresses and scales, and the torus construction is not the block construction of §3. The bundle's note lists the differences.
--   - *Effectiveness.* The paper's “finite program” is rendered by `Represents`: a fixed search on rational approximations returns every mixed derivative, including those in $\nu'$, to any rational accuracy, and bounds on rational boxes. It is required at all real times, negative ones included. Computability of the search in the sense of `Computable` is not a separate clause. The search bounds derivatives on rational boxes only: the global bounds on the derivatives of $F^{\mathrm{cyl}}(\nu)$ are asserted to exist, and no program in the statement returns them.
--   - *Smoothness.* The forces and solutions are smooth on all of $\mathbb{R} \times \mathbb{R}^3$, where the paper takes smoothness at time $0$ one-sided; competitors need only the regularity of their class.
--   - *Machines.* The machine is Mathlib's Post–Turing machine, one move or write per step, and halting is `(Turing.TM0.eval M w).Dom`.
--   - *The constant $B$* is chosen before $\nu$, $M$ and $w$; its only stated property is the bound on $\chi''$.
--   - *The last three sentences.* The two observations are fixed definitions (`Observation.torusEvent`, `Observation.planeEvent`) independent of the data, and $K$ is chosen after the data. That the prescriptions install all local instructions without executing the computation is not a clause of the statement; it concerns the formulas of the bundle, whose sums at each level range over every configuration with a rule.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release preprint, September 27, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf, p. 2, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NavierStokesVelocity.lean (result family 376), Apache License 2.0

import Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms

namespace OAI

noncomputable section
namespace VelocityDetection
open Set Function MeasureTheory Turing
open scoped ContDiff
open Effective Effective.MachineRecipe

theorem main_result :
    ∃ B : ℕ, 0 < B ∧
      (∀ s : ℝ, |deriv (deriv SmoothBump.profile) s| ≤ (B:ℝ)) ∧
    ∀ (ν : ℝ), 0 < ν → ComputableReal ν →
    ∀ (b N : ℕ) [NeZero b] [NeZero N]
      (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)),
    ∃ (Ftor Fcyl : ℝ → VectorField 3),
      (compile B M w).Represents .torus Ftor ∧
      (compile B M w).Represents .cylinder Fcyl ∧
      (ContDiff ℝ ∞ (uncurry (Ftor ν)) ∧
        (∀ t, FactorsThrough (Ftor ν t) PeriodicSpace.cover) ∧
        (∃ K : Set (Coord 2), IsCompact K ∧ (∀ X ∈ K, ∀ i, X i ∈ Ioo (0:ℝ) 1) ∧
          ∀ t X, PeriodicSpace.cover (horizontal X) ∉ PeriodicSpace.cover '' K → Ftor ν t X = 0) ∧
        (∀ T d, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ X,
          ‖iteratedFDeriv ℝ d (uncurry (Ftor ν)) (t,X)‖ ≤ C) ∧
        ∃ u : VectorField 3,
          ContDiff ℝ ∞ (uncurry u) ∧ TorusClass.ComparisonClass u (fun _ _ => 0) ∧
          NavierStokes ν u (fun _ _ => 0) (Ftor ν) ∧
          (Observation.torusEvent u ↔ (TM0.eval M w).Dom) ∧
          ∀ (v : VectorField 3) (p : ScalarField 3), TorusClass.ComparisonClass v p →
            NavierStokes ν v p (Ftor ν) →
            ∀ t ≥ 0, (∀ X, v t X = u t X) ∧ (∀ X, p t X = 0)) ∧
      (ContDiff ℝ ∞ (uncurry (Fcyl ν)) ∧
        UniformDerivatives.Bounded (fun _ : Unit => uncurry (Fcyl ν)) ∧
        (∀ t X z, Fcyl ν t (update X 2 z) = Fcyl ν t X) ∧
        (∀ T : ℝ, ∃ K : Set (Coord 2), IsCompact K ∧ ∀ t ∈ Icc (0:ℝ) T,
          ∀ X : Coord 3, horizontal X ∉ K → Fcyl ν t X = 0) ∧
        ∃ u : VectorField 3,
          ContDiff ℝ ∞ (uncurry u) ∧
          Cylinder.ComparisonClass (fun t x => u t (Cylinder.join x)) (fun _ _ => 0) ∧
          NavierStokes ν u (fun _ _ => 0) (Fcyl ν) ∧
          (∀ t ≥ 0, (∀ x, 0 ≤ u t (Cylinder.join x) 2) ∧
            Integrable (fun x => u t (Cylinder.join x) 2) Cylinder.measure) ∧
          (Observation.planeEvent u ↔ (TM0.eval M w).Dom) ∧
          ∀ (v : VectorField 3) (p : ScalarField 3),
            Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
              (fun t x => p t (Cylinder.join x)) →
            NavierStokes ν v p (Fcyl ν) →
            ∀ t ≥ 0, (∀ X, v t X = u t X) ∧ (∀ X, p t X = 0)) := by sorry

end VelocityDetection
end

end OAI
