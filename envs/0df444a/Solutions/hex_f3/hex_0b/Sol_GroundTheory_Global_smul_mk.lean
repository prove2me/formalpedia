-- Prove2me | solution 1 for GroundTheory.Global.smul_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:48:28.877101+00:00
-- url     : https://prove2.me/submissions/d12cc6b4-deab-472b-93c7-a502e7a9e82e

import Mathlib
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action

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
open IsDedekindDomain NumberField Topology AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
omit [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (σ : L ≃ₐ[K] L) (x : IdeleGroup L) :
    σ • IdeleClassGroup.mk L x = IdeleClassGroup.mk L (σ • x) := by
  rw [smul_idele_eq_ideleEquiv]
  rfl
end GroundTheory.Global
