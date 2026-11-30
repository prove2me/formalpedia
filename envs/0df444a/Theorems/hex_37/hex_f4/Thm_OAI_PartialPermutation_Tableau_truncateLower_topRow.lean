-- Prove2me | Theorems.hex_37.hex_f4.Thm_OAI_PartialPermutation_Tableau_truncateLower_topRow
-- name    : OAI.PartialPermutation.Tableau.truncateLower_topRow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T20:39:38.460773+00:00
-- url     : https://prove2.me/theorems/37f4b8f1-1e7c-40c0-8808-e4daa409ea15
-- title:
--   Truncating the part of a Young diagram below the first row keeps the first row
-- statement:
--   Let $\mu$ be a Young diagram, viewed as a finite set of cells $(r,c)\in\mathbb{N}^2$ (row $r$, column $c$, both counted from $0$) that is closed downward in the componentwise order. For a Young diagram $\nu$ write $\lambda_1(\nu)$ for the length of its first row (row $0$). Let $\mu_{\mathrm{low}}=\{(r,c)\in\mu:r\neq0\}$ be the set of cells outside the first row with the componentwise order, and let $T$ be a standard filling of $\mu_{\mathrm{low}}$, i.e. a bijection $T:\mu_{\mathrm{low}}\to\{0,\dots,|\mu_{\mathrm{low}}|-1\}$ with $T(x)<T(y)$ whenever $x<y$. For $b\in\mathbb{N}$, the *truncation* of $\mu$ is
--
--   $$
--   \mu^{T,b}=\{(0,c)\in\mu\}\ \cup\ \{x\in\mu_{\mathrm{low}}:T(x)<b\},
--   $$
--
--   the whole first row of $\mu$ together with the cells below it whose $T$-label is smaller than $b$; it is again a Young diagram because $T$ is increasing. For every such $\mu$, $T$ and $b$,
--
--   $$
--   \lambda_1\bigl(\mu^{T,b}\bigr)=\lambda_1(\mu).
--   $$
--
--   When $b\le|\mu_{\mathrm{low}}|$, the truncation is a subdiagram of $\mu$ consisting of the full first row and exactly $b$ further cells. It is used to prove the lower bound $\binom{\lambda_1(\mu)}{b}\le f^\mu$ for the number $f^\mu$ of standard Young tableaux, and this lemma records that the first row is untouched.
--
--   **Formalization Note** $\mu^{T,b}$ is `truncateLower μ T b`, defined by filtering `μ.cells` with the condition that the cell lies in `μ` and, if its row index is nonzero, its label under `T` is less than `b`; $\lambda_1$ is `rowLen 0`. No hypothesis on `b` is needed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/PartialPermutation/Truncation.lean#L45-L58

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

theorem OAI.PartialPermutation.Tableau.truncateLower_topRow (μ : YoungDiagram)
    (T : StandardFilling {x : μ.cells // x.1.1 ≠ 0}) (b : ℕ) :
    (truncateLower μ T b).rowLen 0 = μ.rowLen 0 := by sorry
