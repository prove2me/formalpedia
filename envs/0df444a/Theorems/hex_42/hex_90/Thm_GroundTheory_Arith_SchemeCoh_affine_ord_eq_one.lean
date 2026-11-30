-- Prove2me | Theorems.hex_42.hex_90.Thm_GroundTheory_Arith_SchemeCoh_affine_ord_eq_one
-- name    : GroundTheory.Arith.SchemeCoh.affine_ord_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:10:01.656924+00:00
-- url     : https://prove2.me/theorems/4290e68e-1227-4a85-b4df-990083cbcaee
-- title:
--   Scheme Coh: affine ord eq one
-- statement:
--   The Scheme Coh construction uses the affine ord eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L198-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L198-L226

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable {U : X.Opens} (hU : IsAffineOpen U)
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

theorem GroundTheory.Arith.SchemeCoh.affine_ord_eq_one (Z : PrimeDivisor X) (q : Spec Γ(X, U))
    (hq : hU.fromSpec q = Z.point) [Nonempty U] {a : Γ(X, U)} (ha : a ∈ q.asIdeal)
    (hgen : ∀ b ∈ q.asIdeal, ∃ c t : Γ(X, U), t ∉ q.asIdeal ∧ b * t = a * c) :
    Z.ord (X.germToFunctionField U a) = 1 := by sorry
