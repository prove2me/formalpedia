-- Prove2me | Theorems.hex_04.hex_e6.Thm_OAI_Problem313_lowDegree_mass_le_incident_mass
-- name    : OAI.Problem313.lowDegree_mass_le_incident_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T01:33:04.448997+00:00
-- url     : https://prove2.me/theorems/04e695dc-d1ef-49a9-abe3-43687735ac1a
-- title:
--   Low-level mass is covered by coordinate-incident masses
-- statement:
--   Let $\iota$ be finite, $a\ge0$ on subsets of $\iota$, and $k\in\mathbb{R}$. Then
--   $$
--   \sum_{S\ne\emptyset,\ |S|\le k}a_S\le\sum_{i\in\iota}\ \sum_{S\ni i,\ |S|\le k}a_S .
--   $$
--
--   Each nonempty support is counted at least once by one of its coordinates. This reduces the low-level mass to per-coordinate quantities.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SharpThreshold/LowDegreeBounds.lean#L14-L42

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
import Definitions.hex_bb.hex_29.Def_OAI_Combinatorics_SharpThreshold_Probability
import Definitions.hex_bc.hex_b0.Def_OAI_Combinatorics_SharpThreshold_FourierVariance
import Definitions.hex_df.hex_d9.Def_OAI_Combinatorics_SharpThreshold_RussoReindex
import Definitions.hex_fa.hex_93.Def_OAI_Combinatorics_SharpThreshold_FourierDerivative
import Definitions.hex_c6.hex_06.Def_OAI_Combinatorics_SharpThreshold_BooleanDerivative
import Definitions.hex_2f.hex_91.Def_OAI_Combinatorics_SharpThreshold_RestrictionInfluence
import Definitions.hex_90.hex_c8.Def_OAI_Combinatorics_SharpThreshold_RestrictionMassSubtype

open OAI OAI.Problem313
universe u
open Finset

theorem OAI.Problem313.lowDegree_mass_le_incident_mass
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℝ) (ha : ∀ S, 0 ≤ a S) (k : ℝ) :
    (∑ S : Finset ι, if S.Nonempty ∧ (S.card : ℝ) ≤ k then a S else 0) ≤
      ∑ i : ι, ∑ S : Finset ι, if i ∈ S ∧ (S.card : ℝ) ≤ k then a S else 0 := by sorry
