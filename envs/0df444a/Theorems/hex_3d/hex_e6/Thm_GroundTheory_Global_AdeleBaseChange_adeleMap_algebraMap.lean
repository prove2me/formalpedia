-- Prove2me | Theorems.hex_3d.hex_e6.Thm_GroundTheory_Global_AdeleBaseChange_adeleMap_algebraMap
-- name    : GroundTheory.Global.AdeleBaseChange.adeleMap_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T07:01:56.967919+00:00
-- url     : https://prove2.me/theorems/3de68184-3a1a-5d2f-b02e-57d67d08024d
-- title:
--   Adele Base Change: adele Map algebra Map
-- statement:
--   The Adele Base Change construction uses the adele Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Adele/BaseChange/AdeleEquiv.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Adele/BaseChange/AdeleEquiv.lean#L30-L33

import Mathlib
import Definitions.hex_bb.hex_41.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteTensor
import Definitions.hex_b2.hex_f8.Def_GroundTheory_GlobalFields_SemilocalAlgebras_InfiniteAdeleTopology
import Definitions.hex_22.hex_46.Def_GroundTheory_GlobalFields_Adele_BaseChange_AdeleEquiv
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
open IsDedekindDomain NumberField TensorProduct Module Topology
open scoped NumberField.AdeleRing
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Global.AdeleBaseChange.adeleMap_algebraMap (k : K) :
    adeleMap K L (algebraMap K 𝔸[K] k) = algebraMap L 𝔸[L] (algebraMap K L k) := by sorry
