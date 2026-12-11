-- Prove2me | Theorems.hex_08.hex_eb.Thm_StableMatchingBounds_Cone_kthSupportSize_mono
-- name    : StableMatchingBounds.Cone.kthSupportSize_mono
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:22:54.789217+00:00
-- url     : https://prove2.me/theorems/08eb7f7d-b5eb-54f0-ae7b-a5946761930f
-- title:
--   Monotonicity of the extended support size
-- statement:
--   Fix $D$, an outward direction, and $m$. The extended natural size $T(k)$ of the depth-$k$ support is monotone:
--
--   $$
--   i\le j\implies T(i)\le T(j),\qquad T(k)\in\mathbb N\cup\{\infty\}.
--   $$
--
--   A missing support has size $\infty$ in the formalization.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Cone/Principal.lean#L209-L239
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP

open StableMatchingBounds

theorem StableMatchingBounds.Cone.kthSupportSize_mono {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    Monotone (Cone.kthSupportSize D dir m) := by sorry
