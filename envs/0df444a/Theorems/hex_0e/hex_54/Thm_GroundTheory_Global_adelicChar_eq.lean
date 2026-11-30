-- Prove2me | Theorems.hex_0e.hex_54.Thm_GroundTheory_Global_adelicChar_eq
-- name    : GroundTheory.Global.adelicChar_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:27.320291+00:00
-- url     : https://prove2.me/theorems/0e5472ac-6e4e-526f-b24f-894e1ff35c71
-- title:
--   Global: adelic Char eq
-- statement:
--   The Global construction uses the adelic Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L292-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicChar.lean#L292-L295

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Global.adelicChar_eq (x : 𝔸[K]) {k : K}
    (hk : x.2 - algebraMap K _ k ∈ finiteInvDifferent K) :
    adelicChar K x = 𝐞 (-infiniteTrace K (x.1 - algebraMap K _ k)) := by sorry
