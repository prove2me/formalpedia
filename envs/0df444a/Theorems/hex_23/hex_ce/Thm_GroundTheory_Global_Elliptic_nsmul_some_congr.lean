-- Prove2me | Theorems.hex_23.hex_ce.Thm_GroundTheory_Global_Elliptic_nsmul_some_congr
-- name    : GroundTheory.Global.Elliptic.nsmul_some_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:02.835336+00:00
-- url     : https://prove2.me/theorems/23ce6de7-50b5-5579-bbe0-7313b4228bdc
-- title:
--   Elliptic: nsmul some congr
-- statement:
--   The Elliptic construction uses the nsmul some congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L25-L30

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
variable {F : Type*} [Field F] [Algebra F ℂ] (A : WeierstrassCurve F)

theorem GroundTheory.Global.Elliptic.nsmul_some_congr {V₁ V₂ : WeierstrassCurve ℂ} (e : V₁ = V₂) {x y : ℂ}
    (h₁ : V₁.toAffine.Nonsingular x y) (h₂ : V₂.toAffine.Nonsingular x y) {m : ℕ}
    (h : m • (Point.some x y h₁ : V₁.toAffine.Point) = 0) :
    m • (Point.some x y h₂ : V₂.toAffine.Point) = 0 := by sorry
