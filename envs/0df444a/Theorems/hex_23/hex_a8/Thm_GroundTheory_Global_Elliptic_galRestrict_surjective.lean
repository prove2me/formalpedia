-- Prove2me | Theorems.hex_23.hex_a8.Thm_GroundTheory_Global_Elliptic_galRestrict_surjective
-- name    : GroundTheory.Global.Elliptic.galRestrict_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:23.987693+00:00
-- url     : https://prove2.me/theorems/23a8634d-79f0-5c7d-8608-757685014c1c
-- title:
--   Elliptic: gal Restrict surjective
-- statement:
--   The Elliptic construction uses the gal Restrict surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassFieldArtin.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassFieldArtin.lean#L33-L37

import Mathlib
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Theorems.hex_bf.hex_f3.Thm_GroundTheory_LocalField_Abstract_galRestrict_surjective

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
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {H L : IntermediateField K Ω}
  (h : H ≤ L)

theorem GroundTheory.Global.Elliptic.galRestrict_surjective [Normal K H] [Normal K L] :
    Function.Surjective (galRestrict h) := by sorry
