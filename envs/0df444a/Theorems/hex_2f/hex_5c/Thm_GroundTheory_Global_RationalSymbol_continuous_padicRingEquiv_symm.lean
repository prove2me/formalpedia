-- Prove2me | Theorems.hex_2f.hex_5c.Thm_GroundTheory_Global_RationalSymbol_continuous_padicRingEquiv_symm
-- name    : GroundTheory.Global.RationalSymbol.continuous_padicRingEquiv_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:28:31.912619+00:00
-- url     : https://prove2.me/theorems/2f5c603d-0a88-58a8-8590-59979987ae31
-- title:
--   Rational Symbol: continuous padic Ring Equiv symm
-- statement:
--   The Rational Symbol construction uses the continuous padic Ring Equiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L27-L28

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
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
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))

theorem GroundTheory.Global.RationalSymbol.continuous_padicRingEquiv_symm : Continuous (padicRingEquiv v).symm := by sorry
