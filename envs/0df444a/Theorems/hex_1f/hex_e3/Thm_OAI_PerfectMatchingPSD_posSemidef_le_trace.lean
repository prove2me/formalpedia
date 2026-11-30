-- Prove2me | Theorems.hex_1f.hex_e3.Thm_OAI_PerfectMatchingPSD_posSemidef_le_trace
-- name    : OAI.PerfectMatchingPSD.posSemidef_le_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T05:13:45.638873+00:00
-- url     : https://prove2.me/theorems/1fe33c2e-26f2-40d9-9fe9-5871a27a4ba9
-- title:
--   A positive semidefinite matrix is dominated by its trace times the identity
-- statement:
--   Let $R$ be a finite index set and let $A$ be a real symmetric positive semidefinite matrix indexed by $R\times R$. Write $X\preceq Y$ for the Loewner order, meaning that $Y-X$ is positive semidefinite.
--
--   **Theorem.**
--   $$A\preceq\operatorname{tr}(A)\,I.$$
--
--   Equivalently, the largest eigenvalue of a positive semidefinite matrix is at most its trace, so $x^{\mathsf T}Ax\le\operatorname{tr}(A)\,\|x\|^2$ for all vectors $x$. In particular a density matrix ($\rho\succeq0$, $\operatorname{tr}\rho=1$) satisfies $\rho\preceq I$, so $\operatorname{tr}(\rho X)\le\operatorname{tr}X$ for every positive semidefinite $X$. The dimension bound for nearly perfect bit tests uses it in exactly this form.
--
--   **Formalization Note** The Loewner order is the `MatrixOrder` instance on `Matrix R R ℝ`, and the right-hand side is `A.trace • (1 : Matrix R R ℝ)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/SquareRootDisturbance.lean#L73-L92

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

open OAI OAI.PerfectMatchingPSD
universe u_1
open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius
variable {R : Type u_1} [Fintype R] [DecidableEq R]

theorem OAI.PerfectMatchingPSD.posSemidef_le_trace {A : Matrix R R ℝ} (hA : A.PosSemidef) :
    A ≤ A.trace • (1 : Matrix R R ℝ) := by sorry
