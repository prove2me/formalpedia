-- Prove2me | Theorems.hex_27.hex_e2.Thm_GlobalTheory_VerticalUnit_finite_coheight_one_notMem
-- name    : GlobalTheory.VerticalUnit.finite_coheight_one_notMem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:20:08.967185+00:00
-- url     : https://prove2.me/theorems/27e27b1b-56fe-57f6-9faf-4de97d81a4d0
-- title:
--   Vertical Unit: finite coheight one not Mem
-- statement:
--   The Vertical Unit construction uses the finite coheight one not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCoheightOneNotMemOpenGenericPoint.lean#L9-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCoheightOneNotMemOpenGenericPoint.lean#L9-L36

import Mathlib
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoheightOneNotMemOpenGenericPoint
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VerticalUnit

theorem GlobalTheory.VerticalUnit.finite_coheight_one_notMem (X : Scheme.{0}) [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (S : Set X) (hS : IsOpen S) (hη : genericPoint X ∈ S) :
    {x : X | Order.coheight x = 1 ∧ x ∉ S}.Finite := by sorry
