-- Prove2me | Theorems.hex_0c.hex_b9.Thm_GroundTheory_Global_mem_finiteSchwartzBruhat
-- name    : GroundTheory.Global.mem_finiteSchwartzBruhat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:19.673752+00:00
-- url     : https://prove2.me/theorems/0cb9c108-5a0f-5333-ae4c-83932b3608fe
-- title:
--   Global: mem finite Schwartz Bruhat
-- statement:
--   The Global construction uses the mem finite Schwartz Bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L65-L67

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.mem_finiteSchwartzBruhat {f : 𝔸ᶠ[K] → ℂ} :
    f ∈ finiteSchwartzBruhat K ↔ IsLocallyConstant f ∧ HasCompactSupport f := by sorry
