-- Prove2me | Theorems.hex_31.hex_fc.Thm_HypergraphUnreliability_FPRAS_Discrete_machineF_polytime
-- name    : HypergraphUnreliability.FPRAS.Discrete.machineF_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:59:59.431316+00:00
-- url     : https://prove2.me/theorems/31fc817a-2ab4-466f-a103-36087fe8bfea
-- title:
--   The deterministic phase of the discrete sampler is computable in polynomial time
-- statement:
--   The deterministic phase $F$ of the discrete protected-pair sampler is computable in polynomial time by a multi-tape Turing machine. Given the encoding of an input $x$ and the $B(x)$ coins in bridge form, $F$ returns the written output fraction of the sampler; on any other word it returns the empty word.
--
--   Polynomial time here is in the length of the bridge input, which is about $2|x|+B(x)$. So the sampler may do polynomially many exact rational operations per random bit: running the protected chains, the batch averages, the median and the final clipping. All intermediate numerators and denominators have length polynomial in that length.
--
--   **Formalization Note.** Polynomial time is Complexitylib's `Turing.MultiTapeTM.ComputableInPolyTime` with identity encodings. $F$ is `Discrete.machineF` of definition `HypergraphUnreliability_FPRAS_DiscreteMachine`.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Theorem 1.1 (p. 2): polynomial running time, here for the discrete sampler.

import Mathlib
import Definitions.hex_63.hex_0d.Def_HypergraphUnreliability_FPRAS_DiscreteMachine
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

noncomputable section

namespace HypergraphUnreliability.FPRAS

theorem Discrete.machineF_polytime :
    Turing.MultiTapeTM.ComputableInPolyTime Discrete.machineF
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) := by sorry

end HypergraphUnreliability.FPRAS
