-- Prove2me | Theorems.hex_36.hex_78.Thm_OAI_DiscreteFree_MetricWedge_discrete
-- name    : OAI.DiscreteFree.MetricWedge.discrete
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T10:17:09.408174+00:00
-- url     : https://prove2.me/theorems/3678e408-1e67-420a-9663-e95d87a7f0f5
-- title:
--   A wedge of $1$-separated pointed metric spaces is topologically discrete
-- statement:
--   Let $(M_n,d_n)_{n\in\mathbb N}$ be a sequence of metric spaces with base points $o_n\in M_n$. Their *metric wedge* $W=\bigvee_n(M_n,o_n)$ glues all base points into a single point $\ast$. As a set, $W=\{\ast\}\sqcup\bigsqcup_n(M_n\setminus\{o_n\})$, where $(n,x)$ denotes the copy of $x\in M_n\setminus\{o_n\}$. The metric is
--
--   $$
--   d(\ast,(n,x))=d_n(x,o_n),\qquad d((n,x),(n,y))=d_n(x,y),\qquad d((n,x),(m,y))=d_n(x,o_n)+d_m(y,o_m)\quad(n\ne m).
--   $$
--
--   **Theorem.** Suppose every $M_n$ is $1$-separated, i.e. $d_n(x,y)\ge1$ whenever $x\ne y$ in $M_n$. Then the metric topology of the wedge $W$ is discrete: every subset of $W$ is open, or equivalently
--
--   $$
--   \{\xi\}\ \text{is open in } W\quad\text{for every } \xi\in W .
--   $$
--
--   Discreteness matters for the main construction. In a discrete space every compact set is finite. So once a closed ball of the wedge contains infinitely many points, the wedge cannot be proper, i.e. closed balls cannot all be compact.
--
--   **Formalization Note** The wedge is `MetricWedge.Point M o`, an `Option` of a sigma type of the punctured spaces, and the conclusion is the typeclass `DiscreteTopology (Point M o)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/RetainedWedge.lean#L34-L49

import Mathlib
import Definitions.hex_3f.hex_71.Def_DiscreteLipschitzFree
import Definitions.hex_22.hex_69.Def_OAI_Analysis_LipschitzFree_PortGraphs
import Definitions.hex_fd.hex_95.Def_OAI_Analysis_LipschitzFree_RenormingModel
import Definitions.hex_c9.hex_7a.Def_OAI_Analysis_LipschitzFree_Model
import Definitions.hex_d0.hex_c3.Def_OAI_Analysis_LipschitzFree_Parameters
import Definitions.hex_98.hex_70.Def_OAI_Analysis_LipschitzFree_BoxLabels
import Definitions.hex_ce.hex_58.Def_OAI_Analysis_LipschitzFree_MetricClosure
import Definitions.hex_33.hex_36.Def_OAI_Analysis_LipschitzFree_MetricBlock
import Definitions.hex_4f.hex_27.Def_OAI_Analysis_LipschitzFree_Attachment
import Definitions.hex_18.hex_5b.Def_OAI_Analysis_LipschitzFree_Words
import Definitions.hex_5f.hex_ce.Def_OAI_Analysis_LipschitzFree_StatePaths
import Definitions.hex_16.hex_d9.Def_OAI_Analysis_LipschitzFree_SignedTests
import Definitions.hex_02.hex_95.Def_OAI_Analysis_LipschitzFree_GraphWalks
import Definitions.hex_0d.hex_6a.Def_OAI_Analysis_LipschitzFree_Evaluation
import Definitions.hex_d4.hex_76.Def_OAI_Analysis_LipschitzFree_Coordinates
import Definitions.hex_78.hex_ae.Def_OAI_Analysis_LipschitzFree_AffineWeights
import Definitions.hex_2b.hex_ac.Def_OAI_Analysis_LipschitzFree_LabelBumps
import Definitions.hex_45.hex_29.Def_OAI_Analysis_LipschitzFree_ScalarTests
import Definitions.hex_fa.hex_71.Def_OAI_Analysis_LipschitzFree_FiniteQuotients
import Definitions.hex_8c.hex_e6.Def_OAI_Analysis_LipschitzFree_GraphGirth
import Definitions.hex_22.hex_e6.Def_OAI_Analysis_LipschitzFree_ColorCounting
import Definitions.hex_5c.hex_78.Def_OAI_Analysis_LipschitzFree_GraphColoring
import Definitions.hex_8c.hex_0c.Def_OAI_Analysis_LipschitzFree_BlockObstruction
import Definitions.hex_60.hex_9c.Def_OAI_Analysis_LipschitzFree_Functor
import Definitions.hex_0a.hex_63.Def_OAI_Analysis_LipschitzFree_Wedge
import Definitions.hex_17.hex_eb.Def_OAI_Analysis_LipschitzFree_RetainedWedge

open OAI OAI.DiscreteFree OAI.DiscreteFree.MetricWedge
open scoped BigOperators ENNReal
open scoped Classical BigOperators
universe u
variable (M : ℕ → Type u) [∀ n, MetricSpace (M n)] (o : ∀ n, M n)

theorem OAI.DiscreteFree.MetricWedge.discrete (sep : ∀ n (x y : M n), x ≠ y → 1 ≤ dist x y) :
    DiscreteTopology (Point M o) := by sorry
