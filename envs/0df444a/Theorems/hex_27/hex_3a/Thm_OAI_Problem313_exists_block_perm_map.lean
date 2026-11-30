-- Prove2me | Theorems.hex_27.hex_3a.Thm_OAI_Problem313_exists_block_perm_map
-- name    : OAI.Problem313.exists_block_perm_map
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:01:33.897179+00:00
-- url     : https://prove2.me/theorems/273ad263-d730-44f1-bad7-ff9f056865bb
-- title:
--   Block permutations move any subset to any equal-size subset
-- statement:
--   Let $\alpha$ be finite, $B\subseteq\alpha$, and $s,t\subseteq B$ with $|s|=|t|$. Then there is a permutation $\pi$ of $\alpha$ fixing every point outside $B$ with
--   $$
--   \pi(s)=t .
--   $$
--
--   The symmetric group of the block acts transitively on its subsets of each size. Extending by the identity keeps the exterior fixed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/BlockOrbits.lean#L11-L42

import Mathlib
import Definitions.hex_ac.hex_bd.Def_SharpThreshold
import Definitions.hex_ca.hex_48.Def_OAI_Combinatorics_SharpThreshold_Model
import Definitions.hex_08.hex_71.Def_OAI_Combinatorics_SharpThreshold_BlockOrbit
import Definitions.hex_8c.hex_7f.Def_OAI_Combinatorics_SharpThreshold_FourierBasis
import Definitions.hex_bc.hex_22.Def_OAI_Combinatorics_SharpThreshold_FourierOrthogonality
import Definitions.hex_b4.hex_c2.Def_OAI_Combinatorics_SharpThreshold_FourierOption
import Definitions.hex_71.hex_14.Def_OAI_Combinatorics_SharpThreshold_SupportDegree
import Definitions.hex_24.hex_61.Def_OAI_Combinatorics_SharpThreshold_BlockCounting
import Definitions.hex_35.hex_8d.Def_OAI_Combinatorics_SharpThreshold_GraphBlockCapture
import Definitions.hex_2e.hex_84.Def_OAI_Combinatorics_SharpThreshold_Permutation
import Definitions.hex_72.hex_de.Def_OAI_Combinatorics_SharpThreshold_InfluenceReindex
import Definitions.hex_72.hex_5e.Def_OAI_Combinatorics_SharpThreshold_BlockRestrictionSymmetry
import Definitions.hex_5e.hex_e9.Def_OAI_Combinatorics_SharpThreshold_BlockSymmetry
import Definitions.hex_7f.hex_d6.Def_OAI_Combinatorics_SharpThreshold_BlockOrbits

open OAI OAI.Problem313
universe u

theorem OAI.Problem313.exists_block_perm_map {α : Type u} [Fintype α] [DecidableEq α]
    (B s t : Finset α) (hs : s ⊆ B) (ht : t ⊆ B)
    (hc : s.card = t.card) :
    ∃ π : Equiv.Perm α, (∀ u, u ∉ B → π u = u) ∧
      s.map π.toEmbedding = t := by sorry
