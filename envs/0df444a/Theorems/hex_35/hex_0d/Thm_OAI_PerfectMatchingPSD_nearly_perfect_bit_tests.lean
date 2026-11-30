-- Prove2me | Theorems.hex_35.hex_0d.Thm_OAI_PerfectMatchingPSD_nearly_perfect_bit_tests
-- name    : OAI.PerfectMatchingPSD.nearly_perfect_bit_tests
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T05:14:39.180271+00:00
-- url     : https://prove2.me/theorems/350ddb06-06b3-4e36-8f98-cb825616232b
-- title:
--   Dimension lower bound $r\ge2^{q-1}$ for states whose $q$ bits can all be read almost perfectly
-- statement:
--   Let $R$ be a finite index set with $r=|R|$ elements, and consider real $r\times r$ matrices indexed by $R$. Write $X\preceq Y$ for the Loewner order ($Y-X$ positive semidefinite). Let $q\in\mathbb{N}$ and suppose that:
--
--   1. for every bit string $y\in\{0,1\}^q$ there is a real density matrix $\rho_y$, i.e. $\rho_y$ is symmetric positive semidefinite with $\operatorname{tr}\rho_y=1$;
--   2. for every position $i\in\{0,\dots,q-1\}$ there are matrices $F_{i,0},F_{i,1}$ with $0\preceq F_{i,b}$ and $F_{i,0}+F_{i,1}\preceq I$, a two-outcome measurement for the $i$-th bit;
--   3. $\varepsilon\ge0$ satisfies $q\sqrt{\varepsilon}\le\tfrac14$;
--   4. every bit is decoded correctly with probability at least $1-\varepsilon$: $\operatorname{tr}(\rho_yF_{i,y_i})\ge1-\varepsilon$ for all $y$ and $i$.
--
--   **Theorem.** Under these hypotheses
--   $$\frac{2^q}{2}\le r.$$
--
--   So $2^q$ states of dimension $r$ from which each of the $q$ bits can be read off with error at most $\varepsilon$, by measurements that do not depend on the state, force $r\ge2^{q-1}$ as soon as $q\sqrt\varepsilon\le1/4$. In the PSD-rank lower bound for perfect matchings, a small PSD factorization is turned into such a family of states and measurements, and this theorem then forces the factorization size to be exponentially large in $q$.
--
--   **Formalization Note** Bit strings are functions `Fin q → Bool`, with `false` and `true` playing the roles of $0$ and $1$. The Loewner order is the `MatrixOrder` instance, so `0 ≤ F i b` means that $F_{i,b}$ is symmetric positive semidefinite. The conclusion is stated over the reals as `(2:ℝ)^q / 2 ≤ Fintype.card R`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/SequentialTests.lean#L139-L157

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
import Definitions.hex_22.hex_6b.Def_OAI_Combinatorics_MatchingPSD_CutGeometry
import Definitions.hex_50.hex_4a.Def_OAI_Combinatorics_MatchingPSD_CellAverages
import Definitions.hex_92.hex_ca.Def_OAI_Combinatorics_MatchingPSD_SequentialTests

open OAI OAI.PerfectMatchingPSD
universe u_1 u_2
open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius
variable {R : Type u_1} [Fintype R] [DecidableEq R]

theorem OAI.PerfectMatchingPSD.nearly_perfect_bit_tests {q : ℕ}
    (ρ : (Fin q → Bool) → Matrix R R ℝ) (F : Fin q → Bool → Matrix R R ℝ)
    (hρ : ∀ y, (ρ y).PosSemidef) (htρ : ∀ y, (ρ y).trace = 1)
    (hF : ∀ i b, 0 ≤ F i b) (hpair : ∀ i, F i false + F i true ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : (q:ℝ)*Real.sqrt ε ≤ 1/4)
    (hsuccess : ∀ y i, 1-ε ≤ (ρ y * F i (y i)).trace) :
    (2:ℝ)^q / 2 ≤ Fintype.card R := by sorry
