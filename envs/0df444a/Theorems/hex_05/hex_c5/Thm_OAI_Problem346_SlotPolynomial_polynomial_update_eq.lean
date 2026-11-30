-- Prove2me | Theorems.hex_05.hex_c5.Thm_OAI_Problem346_SlotPolynomial_polynomial_update_eq
-- name    : OAI.Problem346.SlotPolynomial.polynomial_update_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T16:46:33.12807+00:00
-- url     : https://prove2.me/theorems/05c5d12e-2a27-4e5f-bc95-2e1902544566
-- title:
--   Relabelling either of two interchangeable, equally labelled slots gives the same slot polynomial
-- statement:
--   Let $R$ be a commutative ring, let $S$ and $I$ be finite sets and let $B$ be any set. For a coefficient array $c\colon I^S\to R$ and a labelling $l\colon S\to B$ of the slots by blocks, the *slot polynomial* is
--
--   $$P_c(l)=\sum_{k\colon S\to I}c(k)\prod_{s\in S}X_{l(s),\,k(s)}\in R[X_{b,i} : (b,i)\in B\times I],$$
--
--   and $l[s\mapsto d]$ denotes the labelling that agrees with $l$ except that slot $s$ receives the label $d$. For $s,t\in S$ let $\tau_{s,t}$ be the transposition of $S$ exchanging $s$ and $t$ (the identity if $s=t$).
--
--   **Theorem.** Let $s,t\in S$ and $d\in B$. Suppose that $l(s)=l(t)$ and that $c$ is invariant under exchanging the slots $s$ and $t$, i.e. $c(k\circ\tau_{s,t})=c(k)$ for every $k\colon S\to I$. Then
--
--   $$P_c\big(l[s\mapsto d]\big)=P_c\big(l[t\mapsto d]\big).$$
--
--   When the derivative of a slot polynomial is expanded as a sum of single-slot replacements, this lemma shows that replacements at interchangeable slots carrying the same label contribute equal terms, so that the sum collapses to a multiple of a single replacement.
--
--   **Formalization Note** $P_c(l)$ is `SlotPolynomial.polynomial c l`, $l[s\mapsto d]$ is `Function.update l s d` and $\tau_{s,t}$ is `Equiv.swap s t`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/FoulkesHowe/SlotDerivative.lean#L109-L126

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

open OAI OAI.Problem346 OAI.Problem346.SlotPolynomial
open scoped BigOperators
variable {R A S I B : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq S]
variable [Fintype S] [Fintype I]

theorem OAI.Problem346.SlotPolynomial.polynomial_update_eq (c : (S → I) → R) (l : S → B) (s t : S) (dst : B)
    (hl : l s = l t)
    (hc : ∀ k, c (k ∘ Equiv.swap s t) = c k) :
    polynomial c (Function.update l s dst) = polynomial c (Function.update l t dst) := by sorry
