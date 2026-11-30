-- Prove2me | solution 1 for GroundTheory.Global.QuasiCharacter.exponent_ofUnitary_mul_modulePow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:40:32.990509+00:00
-- url     : https://prove2.me/submissions/67db1b18-e86b-48b5-882f-87a7dcce0e6e

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
import Theorems.hex_69.hex_2d.Thm_GroundTheory_Global_QuasiCharacter_ofUnitary_unitaryPart_mul_modulePow_exponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.QuasiCharacter
variable {K : Type*} [Field K] [NumberField K]
variable (ψ : QuasiCharacter K)
namespace GroundTheory.Global.QuasiCharacter
theorem _root_.solution (χ : HeckeCharacter K) (σ : ℝ) :
    (ofUnitary χ * modulePow (σ : ℂ)).exponent = σ :=
  (eq_of_ofUnitary_mul_modulePow_eq
    (ofUnitary_unitaryPart_mul_modulePow_exponent (ofUnitary χ * modulePow (σ : ℂ)))).2
end GroundTheory.Global.QuasiCharacter
