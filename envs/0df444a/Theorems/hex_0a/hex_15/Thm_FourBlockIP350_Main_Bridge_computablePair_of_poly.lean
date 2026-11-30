-- Prove2me | Theorems.hex_0a.hex_15.Thm_FourBlockIP350_Main_Bridge_computablePair_of_poly
-- name    : FourBlockIP350.Main.Bridge.computablePair_of_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:22:17.462981+00:00
-- url     : https://prove2.me/theorems/0a152812-4427-50f2-98be-a9e212a85a70
-- title:
--   Computable parameter functions from padded polynomial-time programs
-- statement:
--   Let $g:\mathbb N\times\mathbb N\to\mathbb N$ and $\kappa:\mathbb N\times\mathbb N\to\mathbb N$. Write $\mathrm{enc}(a)$ for the self-delimiting binary encoding of a natural number (unary bit-length, a separator, then the binary digits). Suppose that
--
--   1. a polynomial-time function $k_f$ satisfies $k_f(\mathrm{enc}(a)\,\mathrm{enc}(b))=\kappa(a,b)$, and
--   2. a polynomial-time function $f$ on (word, unary padding) satisfies $f\bigl(\mathrm{enc}(a)\,\mathrm{enc}(b),\,1^{2^{\kappa(a,b)}}\bigr)=\mathrm{enc}(g(a,b))$.
--
--   Then $g$ is a total computable pair function: one multitape Turing machine, started on $\mathrm{enc}(a)\,\mathrm{enc}(b)$, halts with output $\mathrm{enc}(g(a,b))$ for all $a,b$.
--
--   This supplies the computability of the parameter functions $f(k,\bar\Delta)$ and of the dilation period $N(k,\bar\Delta)$ required by the machine statements of the mission.
-- source:
--   Model: A. Montanaro, Computational Complexity lecture notes (Cambridge 2012), §3.4 multitape Turing machines (the IntMul.MultitapeTM model of this mission); simulated model: Boolean multi-stack machines (Mathlib Turing.TM2 with Bool stacks) of the OpenAI polynomial-time library (Definitions.Def_QuantumMaxCutFiniteNumericRuntime). Needed for the running-time statements of Jansen–Ohnesorge–Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming (STOC 2027 #350), Theorem 1.1, Theorem 2.8, Lemma 3.2, Lemma 5.1, Theorem 5.2.

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_6e.hex_3b.Def_FourBlockIP350_Main_BinaryEncoding

namespace FourBlockIP350.Main.Bridge

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem computablePair_of_poly (g : ℕ → ℕ → ℕ) (κ : ℕ × ℕ → ℕ)
    (kf : List Bool → ℕ) (hk : Automatic.Poly kf)
    (hkf : ∀ a b, kf (encNat a ++ encNat b) = κ (a, b))
    (f : List Bool × List Unit → List Bool) (hf : Automatic.Poly f)
    (hfa : ∀ a b, f (encNat a ++ encNat b, List.replicate (2 ^ κ (a, b)) ()) = encNat (g a b)) :
    ComputablePairFunction g := by sorry

end FourBlockIP350.Main.Bridge
