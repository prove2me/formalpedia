-- Prove2me | Theorems.hex_3d.hex_22.Thm_OAI_LipschitzCounterexample_SeparatingStages_support_disjoint
-- name    : OAI.LipschitzCounterexample.SeparatingStages.support_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T19:31:37.806462+00:00
-- url     : https://prove2.me/theorems/3d221c82-a255-4635-a40c-94f964060325
-- title:
--   Separated cube points have disjointly supported bump vectors
-- statement:
--   For $k>0$ and points $s,t\in[-1,1]^k$, let $\hat G_k(s)$ be the normalized bump vector with entries proportional to $\prod_j\psi(ks_j-a_j)$, indexed by integer labels $a\in\{-k,\dots,k\}^k$, where $\psi$ is positive exactly on $(-1,1)$. If some coordinate satisfies $|s_j-t_j|>2/k$, then for every label $a$,
--   $$
--   \hat G_k(s)_a=0\quad\text{or}\quad\hat G_k(t)_a=0 .
--   $$
--
--   This is how distinct points eventually receive orthogonal slot vectors.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzEquivalence/SeparatingCoordinates.lean#L101-L115

import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates

open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.SeparatingStages
universe uIndex uOtherIndex
open scoped BigOperators InnerProductSpace Topology ENNReal

theorem OAI.LipschitzCounterexample.SeparatingStages.support_disjoint {k : ℕ} (hk : 0 < k) {s t : CubeSpace k} (j : Fin k)
    (hst : 2/(k : ℝ) < |s j-t j|) (a : Label k) :
    normalized k s a = 0 ∨ normalized k t a = 0 := by sorry
