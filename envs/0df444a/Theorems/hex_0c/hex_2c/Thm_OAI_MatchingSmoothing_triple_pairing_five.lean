-- Prove2me | Theorems.hex_0c.hex_2c.Thm_OAI_MatchingSmoothing_triple_pairing_five
-- name    : OAI.MatchingSmoothing.triple_pairing_five
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T05:03:28.001676+00:00
-- url     : https://prove2.me/theorems/0c2ccb0b-e77f-4143-8219-e5f9154c6c94
-- title:
--   Five prescribed crossing profiles are realized by perfect matchings of a three-colored set
-- statement:
--   Let $s\in\mathbb{N}$ and let $V_s=A\sqcup B\sqcup C$ be the three-colored set consisting of a set $A$ of $2s+1$ vertices of color $0$, a set $B$ of $2s+1$ vertices of color $1$ and a set $C$ of $2s$ vertices of color $2$, so $|V_s|=6s+2$. For a perfect matching $M$ of $V_s$ (a fixed-point-free involution of $V_s$) its *cross vector* is
--   $$X(M)=\bigl(e_M(A,B),\,e_M(A,C),\,e_M(B,C)\bigr)\in\mathbb{R}^3,$$
--   where $e_M(P,Q)$ is the number of edges of $M$ with one endpoint in $P$ and the other in $Q$.
--
--   **Theorem.** If $s\ge1$, then for each of the five vectors
--   $$(1,0,0),\qquad(0,1,1),\qquad(3,0,0),\qquad(1,2,0),\qquad(1,0,2)$$
--   there is a perfect matching $M$ of $V_s$ whose cross vector $X(M)$ equals that vector.
--
--   With $x_0=(1,0,0)$ these five points are $x_0$, $x_0+(-1,1,1)$, $x_0+(2,0,0)$, $x_0+(0,2,0)$ and $x_0+(0,0,2)$, the points that enter the second-order finite difference used in the interpolation step of the PSD-rank lower bound for perfect matchings. The lemma guarantees that each of these crossing profiles is attained by an actual matching, so that averages over the matchings with a given profile are taken over nonempty sets there.
--
--   **Formalization Note** The vertex type is `TripleVertices s = (Fin (2s+1) ⊕ Fin (2s+1)) ⊕ (Fin s × Bool)` with the coloring `tripleColor`, and the five vectors are listed by an index `j : Fin 5`. The cross vector is `crossVector tripleColor M`. Its coordinate for the color pair $(a,b)$ counts the vertices of color $a$ whose partner has color $b$, which is the number of $a$–$b$ edges.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/AdmissiblePoints.lean#L9-L27

import Mathlib
import Definitions.hex_48.hex_0c.Def_MatchingPSD
import Definitions.hex_52.hex_79.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_b7.hex_44.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension
import Definitions.hex_71.hex_99.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts
import Definitions.hex_e0.hex_2f.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices
import Definitions.hex_75.hex_3e.Def_OAI_Combinatorics_MatchingPSD_TensorBounds
import Definitions.hex_32.hex_98.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities
import Definitions.hex_49.hex_0f.Def_OAI_Combinatorics_MatchingPSD_TableMoments
import Definitions.hex_b8.hex_9e.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels
import Definitions.hex_d5.hex_45.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence
import Definitions.hex_e0.hex_1a.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction
import Definitions.hex_b5.hex_31.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression
import Definitions.hex_c8.hex_c2.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces
import Definitions.hex_a2.hex_cb.Def_OAI_Combinatorics_MatchingPSD_FiberAverages
import Definitions.hex_29.hex_cb.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing
import Definitions.hex_8c.hex_c8.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials
import Definitions.hex_7f.hex_9c.Def_OAI_Combinatorics_MatchingPSD_PartialColorings
import Definitions.hex_a5.hex_b0.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates
import Definitions.hex_cd.hex_61.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials
import Definitions.hex_98.hex_ea.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing
import Definitions.hex_db.hex_17.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers
import Definitions.hex_8d.hex_68.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry
import Definitions.hex_53.hex_ed.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables

open OAI OAI.MatchingSmoothing
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem OAI.MatchingSmoothing.triple_pairing_five {s : ℕ} (hs : 1 ≤ s) (j : Fin 5) :
    ∃ M : Pairing (TripleVertices s), crossVector tripleColor M =
      (![![1,0,0], ![0,1,1], ![3,0,0], ![1,2,0], ![1,0,2]] j : Fin 3 → ℝ) := by sorry
