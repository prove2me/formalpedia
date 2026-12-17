-- Prove2me | Theorems.hex_22.hex_b4.Thm_Young_Hybrid_charPart_delta_eq
-- name    : Young.Hybrid.charPart_delta_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:26:04.55036+00:00
-- url     : https://prove2.me/theorems/22b44582-7d51-571c-b5ec-0aebe64db53a
-- title:
--   The separated integrand (charPart_delta_eq)
-- statement:
--   **The separated integrand**: $1[(c, kg) = 1] charPart \cdot  \delta _{kg}^{(c)}(s)$ is $1[(c, k) = 1] Σ_{S \subseteq  primeBox} \prod _S f_p(s) \cdot  A^S_x \chi  \bar{A'^S_y \chi }$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Prop53Sep`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Sep.lean#L86-L137

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.charPart_delta_eq (α : ℕ × ℕ → ℂ) {k : ℕ} (hk : k ≠ 0) {N : ℝ} {u v : ℕ × ℕ}
    (hu : u ∈ pairs N) (hv : v ∈ pairs N) (x : Σ j : ℕ, DirichletCharacter ℂ j) {s : ℂ}
    (hs : 0 < s.re) :
    (if Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) then
        charPart α x u v * deltaFac x.1 (k * (u.1 * u.2 * v.1 * v.2)) s else 0) =
      if Nat.Coprime x.1 k then
        ∑ S ∈ (primeBox k N).powerset, (∏ p ∈ S, sepF s p) *
          (twist (sepCoeff α k S s) x u * conj (twist (sepCoeff' α k S s) x v))
      else 0 := by sorry
