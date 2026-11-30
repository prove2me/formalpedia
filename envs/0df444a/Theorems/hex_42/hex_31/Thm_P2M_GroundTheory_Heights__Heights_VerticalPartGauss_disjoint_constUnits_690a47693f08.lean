-- Prove2me | Theorems.hex_42.hex_31.Thm_P2M_GroundTheory_Heights__Heights_VerticalPartGauss_disjoint_constUnits_690a47693f08
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPartGauss_disjoint_constUnits_690a47693f08
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:44:18.566797+00:00
-- url     : https://prove2.me/theorems/423131a4-90a9-44ee-9d36-fa4ce7135a0d
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Part Gauss disjoint const Units 690a47693f08: P2 M Ground Theory Heights  Heights Vertical Part Gauss disjoint const Units 690a47693f08
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Part Gauss disjoint const Units 690a47693f08 construction uses the P2 M Ground Theory Heights  Heights Vertical Part Gauss disjoint const Units 690a47693f08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/FiniteSupportLogCoeffGaussNorm.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/FiniteSupportLogCoeffGaussNorm.lean#L49-L58

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_45.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ImportsAlt
import Definitions.hex_bb.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_AevalGenericIdealIff
import Definitions.hex_1d.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_FiniteSupportLogCoeffGaussNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.VerticalPartGauss
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal coeffGaussNorm)
open ObjectsChow (genericIdeal)
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_VerticalPartGauss_disjoint_constUnits_690a47693f08 {P : Ideal (MRing (PBlk n))} {d : ℕ} (hP : IsArithVar P d) :
    Disjoint (constUnits n : Set (MvPolynomial (Fin n) ℤ)) (IndefiniteRowSideFullHecke.ArithBezout.finIdeal P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPartGauss».«disjoint_constUnits» := P2M_GroundTheory_Heights__Heights_VerticalPartGauss_disjoint_constUnits_690a47693f08
