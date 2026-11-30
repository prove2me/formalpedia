-- Prove2me | Theorems.hex_12.hex_d0.Thm_OAI_GAD_tensorMatrix_entropy
-- name    : OAI.GAD.tensorMatrix_entropy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T22:43:23.362358+00:00
-- url     : https://prove2.me/theorems/12d0135f-d0ab-4897-a33c-5fcdb59b9afa
-- title:
--   Von Neumann entropy is additive on tensor products of qubit states
-- statement:
--   Let $n\in\mathbb{N}$ and let $A_1,\dots,A_n$ be complex $2\times2$ density matrices (positive semidefinite with trace one). Their tensor product $A_1\otimes\cdots\otimes A_n$ is the $2^n\times2^n$ matrix whose rows and columns are indexed by bit strings $x,y\in\{0,1\}^n$, with entries
--
--   $$
--   (A_1\otimes\cdots\otimes A_n)_{xy}=\prod_{k=1}^n(A_k)_{x_ky_k}.
--   $$
--
--   Let $S(\sigma)=-\operatorname{tr}\sigma\log\sigma$ denote the von Neumann entropy (natural logarithm, $0\log0=0$).
--
--   **Theorem.**
--
--   $$
--   S(A_1\otimes\cdots\otimes A_n)=\sum_{k=1}^nS(A_k).
--   $$
--
--   For $n=0$ the empty tensor product is the $1\times1$ matrix $(1)$ and both sides are $0$. The theorem is the additivity of von Neumann entropy on product states of $n$ qubits. It is used to evaluate entropies of outputs of memoryless qubit channels on product inputs, since each such output is again a tensor product of single-qubit states.
--
--   **Formalization Note** The tensor product is `tensorMatrix n A` for a family `A : Fin n -> Matrix (Fin 2) (Fin 2) C` (complex entries), defined entrywise by the product formula above on the index type `Fin n -> Fin 2`; the hypothesis is `IsState (A k)` for every `k`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/AmplitudeDamping/PhaseProducts.lean#L51-L64

import Mathlib
import Definitions.hex_7d.hex_9d.Def_AmplitudeDamping
import Definitions.hex_fe.hex_47.Def_OAI_InformationTheory_AmplitudeDamping_Channel
import Definitions.hex_44.hex_ac.Def_OAI_InformationTheory_AmplitudeDamping_MatrixDifferentiation
import Definitions.hex_79.hex_e5.Def_OAI_InformationTheory_AmplitudeDamping_LogDetConvexity
import Definitions.hex_b1.hex_e6.Def_OAI_InformationTheory_AmplitudeDamping_LogDetEntropy
import Definitions.hex_f4.hex_30.Def_OAI_InformationTheory_AmplitudeDamping_Pinching
import Definitions.hex_93.hex_23.Def_OAI_InformationTheory_AmplitudeDamping_GramMatrices
import Definitions.hex_11.hex_29.Def_OAI_InformationTheory_AmplitudeDamping_ScalarDeficit
import Definitions.hex_aa.hex_e3.Def_OAI_InformationTheory_AmplitudeDamping_ThermalEntropy
import Definitions.hex_a3.hex_f3.Def_OAI_InformationTheory_AmplitudeDamping_OutputConvexity
import Definitions.hex_20.hex_74.Def_OAI_InformationTheory_AmplitudeDamping_TensorEntropy
import Definitions.hex_17.hex_cb.Def_OAI_InformationTheory_AmplitudeDamping_PureRecursion
import Definitions.hex_42.hex_17.Def_OAI_InformationTheory_AmplitudeDamping_StateEntropy
import Definitions.hex_0b.hex_ca.Def_OAI_InformationTheory_AmplitudeDamping_EntropyContinuity
import Definitions.hex_ec.hex_61.Def_OAI_InformationTheory_AmplitudeDamping_BlockFactors
import Definitions.hex_45.hex_7e.Def_OAI_InformationTheory_AmplitudeDamping_Naimark
import Definitions.hex_89.hex_c4.Def_OAI_InformationTheory_AmplitudeDamping_HolevoInformation
import Definitions.hex_28.hex_41.Def_OAI_InformationTheory_AmplitudeDamping_OutputEntropy
import Definitions.hex_fe.hex_30.Def_OAI_InformationTheory_AmplitudeDamping_EnsembleBounds
import Definitions.hex_08.hex_7d.Def_OAI_InformationTheory_AmplitudeDamping_PhaseStates
import Definitions.hex_2b.hex_53.Def_OAI_InformationTheory_AmplitudeDamping_PhaseProducts

open OAI OAI.GAD
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Matrix

theorem OAI.GAD.tensorMatrix_entropy (n : ℕ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ k, IsState (A k)) : entropy (tensorMatrix n A) = ∑ k, entropy (A k) := by sorry
