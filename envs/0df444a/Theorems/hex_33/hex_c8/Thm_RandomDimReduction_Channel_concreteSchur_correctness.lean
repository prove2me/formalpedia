-- Prove2me | Theorems.hex_33.hex_c8.Thm_RandomDimReduction_Channel_concreteSchur_correctness
-- name    : RandomDimReduction.Channel.concreteSchur_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:32:03.804887+00:00
-- url     : https://prove2.me/theorems/33c84b7d-2eb2-5612-a14c-e982c8bc5614
-- title:
--   Correctness of the concrete coset–Fourier Schur transform
-- statement:
--   Let $n,d$ be positive integers and let $r$ satisfy $d\le 2^r$. Use the shared labelled Young Specht model. Let $A$ be the explicit shape-strip synthesis matrix, let $S$ be its adjoint reindexed in physical-word and Schur coordinates, and let $U_{\mathrm{CF}}$ be the constructed coherent coset–Fourier unitary.
--
--   The matrix $S$ is the matrix of a Schur transform for this Specht model. Moreover, for the fixed tableau width $q=\operatorname{qubits}(n)+1$ and every proof of $n\le 2^q$, the initialized-register inclusions satisfy
--
--   $$
--   U_{\mathrm{CF}}V_{\mathrm{raw}}=V_{\mathrm{Fourier}}F A^\dagger,
--   $$
--
--   where $F$ is the shape-strip Fourier-column matrix, $V_{\mathrm{raw}}$ includes the bounded raw-word register, and $V_{\mathrm{Fourier}}$ includes the Fourier register.
--
--   This connects the exact Schur specification with the concrete coherent operation used in the forward and inverse stages of Algorithm 5.2. The Schur-transform specification includes the tensor-power identity for every complex matrix, including singular matrices.
-- source:
--   Lowe and Tan, Random dimension reduction and learning symmetric properties of quantum states, pinned STOC 2027 submission #994, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/994.pdf, p.15, Section 5.1, Eq.(13) and Theorem 5.1; p.16, Algorithm 5.2, steps 1 and 4. Supporting exact coordinate realization in the constructive proof.

import Definitions.hex_16.hex_b8.Def_RDR_Implementation_Data
set_option autoImplicit false
noncomputable section
open Matrix RandomDimReduction.Channel
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable Classical.decEq

theorem RandomDimReduction.Channel.concreteSchur_correctness {n r d : ℕ}
    (hn : 0 < n) (hd : 1 ≤ d) (hfit : d ≤ 2^r) :
    (∃ S : SchurTransform (youngSpechtModel n) d,
      S.U = shapeStripSchurMatrix n r d hfit) ∧
    (∀ hq : n ≤ 2^(qubits n+1),
      (wordCosetSchurUnitary n r hn : Op (Bits (wordCosetWidth n r (qubits n+1)))) *
        inclusionMatrix (boundedCosetRawEmbedding n r d (qubits n+1)) =
      inclusionMatrix (boundedCosetFourierEmbedding n r d (qubits n+1) hq) *
        shapeStripFourierColumns n r d hfit * (shapeStripSynthesis n r d hfit)ᴴ) := by sorry
