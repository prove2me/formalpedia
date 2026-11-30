-- Prove2me | Theorems.hex_1d.hex_7f.Thm_OAI_Saxl_paired_term_projection
-- name    : OAI.Saxl.paired_term_projection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T00:43:35.418403+00:00
-- url     : https://prove2.me/theorems/1d7f4608-0873-4b9a-913e-37a24ef02ec3
-- title:
--   Orbit projection of a single paired-sum term selects exactly the complementary pair
-- statement:
--   Throughout, $[n]=\{0,1,\dots,n-1\}$ and $S_n$ is the symmetric group on $[n]$. For $n,d\in\mathbb{N}$ let $W_{n,d}$ be the space of complex-valued functions on words $w:[n]\to[d]$, with basis vectors $e_w$ (the indicator function of $w$); $S_n$ acts by permuting positions, $(g\cdot x)(w)=x(w\circ g)$, so that $g\cdot e_w=e_{w\circ g^{-1}}$. Thus $W_{n,d}\cong(\mathbb{C}^d)^{\otimes n}$ with $S_n$ permuting the tensor factors. Words over the pair alphabet $[d]\times[d]$ are identified with words over $[d^2]$; for words $b,b':[n]\to[d]$ write $(b,b')$ for the word $i\mapsto(b_i,b'_i)$. The pair-sum map $\Sigma:W_{n,d^2}\to W_{n,e}$ is the $S_n$-equivariant linear map with $\Sigma(e_{(b,b')})(c)=1$ if $b_i+b'_i=c_i$ for every $i$ (letters read as integers) and $\Sigma(e_{(b,b')})(c)=0$ otherwise; it is the $n$-th tensor power of the letter map $e_{(x,y)}\mapsto e_{x+y}$ (with $e_{x+y}=0$ when $x+y\ge e$). For a word $t:[n]\to[e]$, the orbit projection $\pi_t$ on $W_{n,e}$ keeps the coordinates of the words in the $S_n$-orbit $\{t\circ k:k\in S_n\}$ of $t$ and sets all other coordinates to $0$; it is $S_n$-equivariant.
--
--   Let $H\le S_n$ be a subgroup, let $a:[n]\to[d]$ and $t:[n]\to[e]$ be words and let $\omega\in H$. Assume (i) $t\circ g=t$ for every $g\in H$; (ii) the map $i\mapsto(t_i,a_i)$ is injective; (iii) $a_i+a_{\omega(i)}=t_i$ for every $i\in[n]$. Then for all $g,h\in H$,
--
--   $$
--   \pi_t\Bigl(\Sigma\bigl(e_{(a\circ g,\;a\circ h)}\bigr)\Bigr)=\begin{cases}e_t,& h=\omega g,\\ 0,& h\neq\omega g,\end{cases}
--   $$
--
--   where $\omega g=\omega\circ g$ is the product in $S_n$. Thus, among all terms $e_{(a\circ g,a\circ h)}$ of the tensor square of a signed sum over $H$, only the pairs $(g,\omega g)$ reach the $S_n$-orbit of $t$ under the pair-sum map, and each of them contributes exactly $e_t$. This term-by-term computation underlies the evaluation of the orbit projection of the paired sum of a squared alternating word, which is used in the analysis of the tensor square of the staircase Specht module.
--
--   **Formalization Note** The pair word $(b,b')$ is `mergeWords b b'`, with pairs encoded in `Fin (d*d)` through `finProdFinEquiv`; $\Sigma$ is `pairSumMap n d e`, $\pi_t$ is `orbitProjection t`, and $e_t$ is `Pi.single t 1`. Hypothesis (iii) is an identity of natural numbers between the values of the letters.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/RepeatedProjection.lean#L157-L207

import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit
import Definitions.hex_29.hex_e6.Def_OAI_RepresentationTheory_Saxl_BandGlue
import Definitions.hex_ac.hex_11.Def_OAI_RepresentationTheory_Saxl_SignEquivalence
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_f7.hex_61.Def_OAI_RepresentationTheory_Saxl_StripExtension
import Definitions.hex_4d.hex_95.Def_OAI_RepresentationTheory_Saxl_SizedStrips
import Definitions.hex_b2.hex_f0.Def_OAI_RepresentationTheory_Saxl_HorizontalRemoval
import Definitions.hex_46.hex_b3.Def_OAI_RepresentationTheory_Saxl_YoungRule
import Definitions.hex_7f.hex_2e.Def_OAI_RepresentationTheory_Saxl_CyclicTensor
import Definitions.hex_9a.hex_fe.Def_OAI_RepresentationTheory_Saxl_RepeatedProjection

open OAI OAI.Saxl
open scoped TensorProduct
universe uX

theorem OAI.Saxl.paired_term_projection {n d e : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (a : Fin n → Fin d) (t : Fin n → Fin e) (ω : H)
    (ht : ∀ g : H, ∀ i, t (g.val i) = t i)
    (ha : Function.Injective (fun i => (t i, a i)))
    (hω : ∀ i, (a i).val + (a (ω.val i)).val = (t i).val) (g h : H) :
    orbitProjection t (pairSumMap n d e (Pi.single
      (mergeWords (a ∘ g.val) (a ∘ h.val)) 1)) =
      if h = ω*g then Pi.single t 1 else 0 := by sorry
