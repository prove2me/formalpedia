-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.coe_finiteOrderEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:36:40.595339+00:00
-- url     : https://prove2.me/submissions/8d491fca-ae00-4415-a424-187becad103d

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence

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
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (χ : PrimitiveDirichletCharacter) :
    (finiteOrderEquiv χ : HeckeCharacter ℚ) = heckeCharacter χ.2.1 :=
  rfl
end GroundTheory.Global.DirichletHecke
