-- Prove2me | Theorems.hex_41.hex_9d.Thm_APSCounting893_Main_symbolic_resultant_criterion
-- name    : APSCounting893.Main.symbolic_resultant_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:13:36.009203+00:00
-- url     : https://prove2.me/theorems/419d570b-8bef-5d8f-85c4-4f9d2065c025
-- title:
--   Equation (6.2) — APS and the symbolic trailing constant coefficient
-- statement:
--   Let $I$ be a valid reduced rational circuit representing $F:\mathbb C^n\to\mathbb C^{n+1}$, with $n>0$ and image-closure dimension $n$. Let $R_\Theta$ be its actual symbolic normalized homogeneous resultant and put
--   $$
--   p(\Theta)=\left(\mathrm{TC}_t\mathrm{TC}_w\mathrm{TC}_\epsilon R_\Theta\right)(\Theta,0).
--   $$
--   Then
--   $$
--   0\in\overline{F(\mathbb C^n)}^{\mathrm{Zar}}
--   \iff p=0.
--   $$
--   The right side asserts an identity of rational polynomials in all projection, affine-line and separating-form parameters. This is the symbolic criterion used to analyze finite random parameter choices; no supplied factorization or oracle for APS replaces the actual resultant.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 5.3 and Section 6.2, Equation (6.2), printed pp. 23–24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_af.hex_2d.Def_APSCounting893_Main_SymbolicSampledResultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.symbolic_resultant_criterion (I : ReducedCircuit) :
    hasAPS I.rawMap.F ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin 4 => 0))
        (nestedTrailing (List.ofFn
          (fun i : Fin 3 => i.castSucc.natAdd (I.n+I.n+(I.n+1))))
          (symbolicSampledResultant I)) = 0 := by sorry
