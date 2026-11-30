-- Prove2me | Theorems.hex_39.hex_a8.Thm_OAI_PartialPermutation_Tableau_binomial_lower_bound
-- name    : OAI.PartialPermutation.Tableau.binomial_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T20:41:01.766106+00:00
-- url     : https://prove2.me/theorems/39a835db-229c-4514-a2ff-e768226eb71d
-- title:
--   A binomial lower bound for standard Young tableaux from the first row
-- statement:
--   Let $\mu$ be a Young diagram with $n$ cells whose first row has length $\lambda_1$, and let $f^\mu$ be the number of standard Young tableaux of shape $\mu$, i.e. of bijections from the cells of $\mu$ to $\{0,1,\dots,n-1\}$ that increase strictly along every row and down every column. For every natural number $b$ with $b\le\min(\lambda_1,\,n-\lambda_1)$,
--
--   $$
--   \binom{\lambda_1}{b}\le f^\mu .
--   $$
--
--   Here $n-\lambda_1$ is the number of cells below the first row. Applied to $\mu$ or to its transpose, the bound gives lower estimates for $f^\mu$, the degree of the irreducible representation of $S_n$ indexed by $\mu$, in terms of the longest line of $\mu$ and the number of cells outside it.
--
--   **Formalization Note** $\lambda_1$ is `μ.rowLen 0`, $n$ is `μ.cells.card`, the difference `μ.cells.card - μ.rowLen 0` is natural-number subtraction (no truncation occurs since $\lambda_1\le n$), and $f^\mu$ is `standardCount μ`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/PartialPermutation/Truncation.lean#L105-L118

import Mathlib
import Definitions.hex_f9.hex_4b.Def_PartialPermutation
import Definitions.hex_cd.hex_e2.Def_OAI_RepresentationTheory_PartialPermutation_SchurAverage
import Definitions.hex_91.hex_3a.Def_OAI_RepresentationTheory_PartialPermutation_ModuleTransport
import Definitions.hex_be.hex_43.Def_OAI_RepresentationTheory_PartialPermutation_Components
import Definitions.hex_d8.hex_7d.Def_OAI_RepresentationTheory_PartialPermutation_CentralKernels
import Definitions.hex_23.hex_eb.Def_OAI_RepresentationTheory_PartialPermutation_CompleteKernels
import Definitions.hex_2b.hex_d6.Def_OAI_RepresentationTheory_PartialPermutation_RegularRepresentation
import Definitions.hex_2a.hex_30.Def_OAI_RepresentationTheory_PartialPermutation_Plancherel
import Definitions.hex_1d.hex_d3.Def_OAI_RepresentationTheory_PartialPermutation_TrivialRepresentation
import Definitions.hex_dd.hex_22.Def_OAI_RepresentationTheory_PartialPermutation_ConvolutionKernels
import Definitions.hex_57.hex_91.Def_OAI_RepresentationTheory_PartialPermutation_ComponentGeometry
import Definitions.hex_03.hex_05.Def_OAI_RepresentationTheory_PartialPermutation_SmallKernels
import Definitions.hex_30.hex_f6.Def_OAI_RepresentationTheory_PartialPermutation_ProjectionCovers
import Definitions.hex_e9.hex_32.Def_OAI_RepresentationTheory_PartialPermutation_Restriction
import Definitions.hex_53.hex_a3.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicMatrices
import Definitions.hex_ec.hex_93.Def_OAI_RepresentationTheory_PartialPermutation_IsotypicKernels
import Definitions.hex_93.hex_db.Def_OAI_RepresentationTheory_PartialPermutation_Equivalences
import Definitions.hex_7a.hex_2f.Def_OAI_RepresentationTheory_PartialPermutation_SymmetricTransfer
import Definitions.hex_c9.hex_3b.Def_OAI_RepresentationTheory_PartialPermutation_StandardTableaux
import Definitions.hex_e7.hex_1f.Def_OAI_RepresentationTheory_PartialPermutation_RankFillings
import Definitions.hex_68.hex_1a.Def_OAI_RepresentationTheory_PartialPermutation_DiagonalBounds
import Definitions.hex_40.hex_49.Def_OAI_RepresentationTheory_PartialPermutation_FillingExtensions
import Definitions.hex_a0.hex_c4.Def_OAI_RepresentationTheory_PartialPermutation_Interleavings
import Definitions.hex_2b.hex_6a.Def_OAI_RepresentationTheory_PartialPermutation_RowBounds
import Definitions.hex_e1.hex_ed.Def_OAI_RepresentationTheory_PartialPermutation_Truncation

open OAI OAI.PartialPermutation OAI.PartialPermutation.Tableau
open Finset

theorem OAI.PartialPermutation.Tableau.binomial_lower_bound (μ : YoungDiagram) (b : ℕ)
    (hb : b ≤ min (μ.rowLen 0) (μ.cells.card-μ.rowLen 0)) :
    (μ.rowLen 0).choose b ≤ standardCount μ := by sorry
