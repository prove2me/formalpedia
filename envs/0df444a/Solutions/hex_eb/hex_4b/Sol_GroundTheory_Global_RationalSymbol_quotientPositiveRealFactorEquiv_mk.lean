-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.quotientPositiveRealFactorEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:07.612737+00:00
-- url     : https://prove2.me/submissions/6d7344fe-18ab-4f4f-96aa-39ccdf271448

import Mathlib
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup IntermediateField Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.RationalSymbol
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (x : IdeleClassGroup ℚ) :
    quotientPositiveRealFactorEquiv (x : IdeleClassGroup ℚ ⧸ positiveRealFactor) =
      reciprocityMap x :=
  rfl
end GroundTheory.Global.RationalSymbol
