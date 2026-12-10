-- Prove2me | Theorems.hex_19.hex_81.Thm_GlobalTheory_T_sumTwoPointFunction_multiples_natural_charP
-- name    : GlobalTheory.T.sumTwoPointFunction_multiples_natural_charP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:17:40.627698+00:00
-- url     : https://prove2.me/theorems/1981a76a-535f-514c-bac2-e74e49212b64
-- title:
--   T: sum Two Point Function multiples natural char P
-- statement:
--   The T construction uses the sum Two Point Function multiples natural char P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwoPointFunctionMultiplesNaturalCharPStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumTwoPointFunctionMultiplesNaturalCharPStatement.lean#L10-L11

import Mathlib
import Definitions.hex_52.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwoPointFunctionMultiplesNaturalCharP
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_4b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTwoPointFunctionMultiplesNaturalCharPStatement
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sumTwoPointFunction_multiples_natural_charP : ∀ (p : ℕ) (R : Type) [CommRing R], (p : R) = 0 → ∀ (A : Over (Sp R)) [GrpObj A] (f : Fn1 A) (g : Fn2 A), IsAdd f g → ∀ (D : Type) [CommRing D] [Algebra R D] (D' : Type) [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D') (x : Pt A D), _root_.GlobalTheory.PtExt.chi p g D' (spOver φ ≫ x) - φ (_root_.GlobalTheory.PtExt.chi p g D x) = f D D' φ (x ^ p) - f D D' φ 1 := by sorry
