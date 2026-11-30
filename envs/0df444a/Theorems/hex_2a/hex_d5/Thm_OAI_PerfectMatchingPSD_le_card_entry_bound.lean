-- Prove2me | Theorems.hex_2a.hex_d5.Thm_OAI_PerfectMatchingPSD_le_card_entry_bound
-- name    : OAI.PerfectMatchingPSD.le_card_entry_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T05:17:34.266809+00:00
-- url     : https://prove2.me/theorems/2ad52521-ee6c-48c0-854c-4aeeefb36a70
-- title:
--   An entrywise bound $|E_{ij}|\le b$ implies the Loewner bound $E\preceq r\,b\,I$
-- statement:
--   Let $R$ be a finite index set with $r=|R|$ elements, and let $E$ be a real symmetric matrix indexed by $R\times R$. Let $b\ge0$ satisfy $|E_{ij}|\le b$ for all $i,j\in R$. Write $X\preceq Y$ for the Loewner order ($Y-X$ positive semidefinite).
--
--   **Theorem.**
--   $$E\preceq r\,b\,I.$$
--
--   Equivalently, $x^{\mathsf T}Ex\le r\,b\,\|x\|^2$ for every $x\in\mathbb{R}^R$, so every eigenvalue of $E$ is at most $rb$. This crude, dimension-explicit operator bound turns entrywise control of a symmetric matrix into domination by a multiple of the identity. Domination of this kind is needed when an interpolated combination of PSD factor matrices has to be compared with the identity.
--
--   **Formalization Note** Symmetry is `E.IsHermitian` for a real matrix, and the right-hand side is `((Fintype.card R : ℝ) * b) • (1 : Matrix R R ℝ)` in the `MatrixOrder` Loewner order.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/MatrixBounds.lean#L23-L48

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
open scoped MatrixOrder
variable {R : Type u_1} [Fintype R] [DecidableEq R]

theorem OAI.PerfectMatchingPSD.le_card_entry_bound {E : Matrix R R ℝ} (hE : E.IsHermitian)
    {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ i j, |E i j| ≤ b) :
    E ≤ ((Fintype.card R : ℝ)*b) • (1 : Matrix R R ℝ) := by sorry
