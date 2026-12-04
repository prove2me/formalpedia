-- Prove2me | Theorems.hex_15.hex_7a.Thm_GroundTheory_Global_differentiableOn_artinLogL
-- name    : GroundTheory.Global.differentiableOn_artinLogL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:52.291717+00:00
-- url     : https://prove2.me/theorems/157a3bdd-c32e-570a-a606-7dce359afdcf
-- title:
--   Global: differentiable On artin Log L
-- statement:
--   The Global construction uses the differentiable On artin Log L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L220-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L220-L239

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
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
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.differentiableOn_artinLogL (f : Gal(L/K) → ℂ) :
    DifferentiableOn ℂ (artinLogL K L f) {s | 1 < s.re} := by sorry
