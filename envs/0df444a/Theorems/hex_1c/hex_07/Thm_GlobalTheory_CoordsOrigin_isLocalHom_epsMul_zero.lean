-- Prove2me | Theorems.hex_1c.hex_07.Thm_GlobalTheory_CoordsOrigin_isLocalHom_epsMul_zero
-- name    : GlobalTheory.CoordsOrigin.isLocalHom_epsMul_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:49:03.262258+00:00
-- url     : https://prove2.me/theorems/1c079c30-072d-5f6a-bf88-a8d243cd7d0c
-- title:
--   Coords Origin: is Local Hom eps Mul zero
-- statement:
--   The Coords Origin construction uses the is Local Hom eps Mul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorEqOfTangentDerivativeAtOriginEq.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorEqOfTangentDerivativeAtOriginEq.lean#L42-L44

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_fe.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingDualNumber
import Definitions.hex_6e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorEqOfTangentDerivativeAtOriginEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CoordsOrigin
noncomputable section
open GlobalTheory GlobalTheory.CoordsOrigin
variable {R : Type} [CommRing R] [IsLocalRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.CoordsOrigin.isLocalHom_epsMul_zero : IsLocalHom (epsMul (0 : R)) := by sorry
