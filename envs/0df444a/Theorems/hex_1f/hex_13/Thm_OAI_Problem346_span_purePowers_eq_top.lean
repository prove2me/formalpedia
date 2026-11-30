-- Prove2me | Theorems.hex_1f.hex_13.Thm_OAI_Problem346_span_purePowers_eq_top
-- name    : OAI.Problem346.span_purePowers_eq_top
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T16:54:31.071979+00:00
-- url     : https://prove2.me/theorems/1f1338ce-e10f-436d-8f83-31aa53c782c7
-- title:
--   Pure powers $v^b$ span the symmetric power $\mathrm{Sym}^bV$
-- statement:
--   Let $V$ be a complex vector space (of arbitrary dimension) and let $b\in\mathbb{N}$. Inside the symmetric algebra of $V$, let $\mathrm{Sym}^bV$ be the linear span of all products $v_1v_2\cdots v_b$ with $v_1,\dots,v_b\in V$. For $v\in V$ the *pure power* $v^b=v\cdots v$ ($b$ factors) is such a product.
--
--   **Theorem.** The pure powers span $\mathrm{Sym}^bV$:
--
--   $$\operatorname{span}_{\mathbb{C}}\{\,v^b : v\in V\,\}=\mathrm{Sym}^bV .$$
--
--   This includes $b=0$, where $\mathrm{Sym}^0V=\mathbb{C}\cdot1$ and $v^0=1$.
--
--   Every element of $\mathrm{Sym}^bV$ is therefore a finite linear combination of $b$-th powers of vectors. Consequently a linear map out of $\mathrm{Sym}^bV$ is determined by its values on pure powers, which reduces identities on symmetric powers to the diagonal case $v_1=\dots=v_b$.
--
--   **Formalization Note** $\mathrm{Sym}^bV$ is `SymPow b V`, a submodule of `SymmetricAlgebra ℂ V` regarded as a type, and $v^b$ is `symMonomial b V (fun _ => v)`; the statement says that the span of the range of this map is `⊤` in `SymPow b V`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/FoulkesHowe/PowerSpan.lean#L13-L32

import Mathlib
import Definitions.hex_54.hex_e1.Def_FoulkesHowe
import Definitions.hex_b5.hex_6f.Def_OAI_RepresentationTheory_FoulkesHowe_Model
import Definitions.hex_a4.hex_38.Def_OAI_RepresentationTheory_FoulkesHowe_DegreeOne
import Definitions.hex_ee.hex_a2.Def_OAI_RepresentationTheory_FoulkesHowe_Functoriality
import Definitions.hex_01.hex_76.Def_OAI_RepresentationTheory_FoulkesHowe_LinearCase
import Definitions.hex_05.hex_48.Def_OAI_RepresentationTheory_FoulkesHowe_PermanentPairing
import Definitions.hex_d3.hex_9a.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricLift
import Definitions.hex_51.hex_30.Def_OAI_RepresentationTheory_FoulkesHowe_AlgebraEvaluation
import Definitions.hex_20.hex_be.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricDual
import Definitions.hex_42.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_TensorPresentation
import Definitions.hex_04.hex_d9.Def_OAI_RepresentationTheory_FoulkesHowe_FiniteDimension
import Definitions.hex_66.hex_4a.Def_OAI_RepresentationTheory_FoulkesHowe_MonomialMultilinear
import Definitions.hex_4c.hex_0e.Def_OAI_RepresentationTheory_FoulkesHowe_Spanning
import Definitions.hex_f9.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Actions
import Definitions.hex_e5.hex_3e.Def_OAI_RepresentationTheory_FoulkesHowe_Naturality
import Definitions.hex_9a.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_DualEmbedding
import Definitions.hex_21.hex_9c.Def_OAI_RepresentationTheory_FoulkesHowe_PairingConstruction
import Definitions.hex_53.hex_67.Def_OAI_RepresentationTheory_FoulkesHowe_FoulkesMultilinear
import Definitions.hex_a7.hex_a8.Def_OAI_RepresentationTheory_FoulkesHowe_CanonicalMap
import Definitions.hex_21.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Multiplication
import Definitions.hex_b0.hex_26.Def_OAI_RepresentationTheory_FoulkesHowe_VanishingInduction
import Definitions.hex_b5.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_DiagonalCoefficient
import Definitions.hex_cc.hex_74.Def_OAI_RepresentationTheory_FoulkesHowe_FirstLabels
import Definitions.hex_a4.hex_82.Def_OAI_RepresentationTheory_FoulkesHowe_FlattenedForm
import Definitions.hex_e2.hex_d4.Def_OAI_RepresentationTheory_FoulkesHowe_MultilinearPolynomial
import Definitions.hex_d0.hex_5a.Def_OAI_RepresentationTheory_FoulkesHowe_BlockWeight
import Definitions.hex_c9.hex_f1.Def_OAI_RepresentationTheory_FoulkesHowe_FirstPolynomial
import Definitions.hex_cd.hex_c5.Def_OAI_RepresentationTheory_FoulkesHowe_PolynomialShift
import Definitions.hex_35.hex_eb.Def_OAI_RepresentationTheory_FoulkesHowe_FirstCounts
import Definitions.hex_61.hex_2a.Def_OAI_RepresentationTheory_FoulkesHowe_SlotDerivative
import Definitions.hex_9f.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_TransferEndpoints

open OAI OAI.Problem346
universe u v

theorem OAI.Problem346.span_purePowers_eq_top (b : ℕ) (V : Type u)
    [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (fun x : V => symMonomial b V (fun _ => x))) = ⊤ := by sorry
