-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.coe_heckeCharacter_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:51.040897+00:00
-- url     : https://prove2.me/submissions/0e1de3b2-cd46-40d3-a797-119f9708d808

import Mathlib
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Theorems.hex_9c.hex_52.Thm_GroundTheory_Global_DirichletHecke_coe_galoisCharacter
import Theorems.hex_4f.hex_64.Thm_GroundTheory_Global_DirichletHecke_heckeCharacter_apply
import Theorems.hex_12.hex_3b.Thm_GroundTheory_Global_RationalSymbol_cycCharacter_reciprocityMap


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
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (x : IdeleClassGroup ℚ) :
    (heckeCharacter χ x : ℂ) = χ (ProfiniteInteger.proj (modulus N) ((unitPart x)⁻¹ : ℤ̂ˣ)) := by
  rw [heckeCharacter_apply, coe_galoisCharacter, cycCharacter_reciprocityMap]
end GroundTheory.Global.DirichletHecke
