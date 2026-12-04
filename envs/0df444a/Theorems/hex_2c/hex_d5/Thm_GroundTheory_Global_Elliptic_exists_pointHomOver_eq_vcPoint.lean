-- Prove2me | Theorems.hex_2c.hex_d5.Thm_GroundTheory_Global_Elliptic_exists_pointHomOver_eq_vcPoint
-- name    : GroundTheory.Global.Elliptic.exists_pointHomOver_eq_vcPoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:05:29.386853+00:00
-- url     : https://prove2.me/theorems/2cd58155-bd8f-56c9-a3d4-9d8a0fbe5b1a
-- title:
--   Elliptic: exists point Hom Over eq vc Point
-- statement:
--   The Elliptic construction uses the exists point Hom Over eq vc Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L75-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L75-L93

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Definitions.hex_35.hex_a2.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremPointHom
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_d3.hex_fe.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFrobenius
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
open NumberField Module IsDedekindDomain IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
  GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
universe u
variable {k : Type u} [Field k] [DecidableEq k] [PerfectField k] (Ω : Type u) [Field Ω]
  [Algebra k Ω] [IsAlgClosed Ω] [DecidableEq Ω]

theorem GroundTheory.Global.Elliptic.exists_pointHomOver_eq_vcPoint {T : WeierstrassCurve k} [T.IsElliptic] (hT : IsShortForm T)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (ψ : Isogeny T T) (hψ : ψ.degree = 1) :
    ∃ (u : kˣ) (hu : scaleChange u • T = T), (u : k) ^ 12 = 1 ∧ T.a₄ = (u : k) ^ 4 * T.a₄ ∧
      T.a₆ = (u : k) ^ 6 * T.a₆ ∧ ∀ P, pointHomOver Ω ψ P = vcPoint (scaleChange u) hu P := by sorry
