-- Prove2me | Theorems.hex_08.hex_c7.Thm_GroundTheory_Global_RationalSymbol_mem_maximalAbelianExtension_of_pow_eq_one
-- name    : GroundTheory.Global.RationalSymbol.mem_maximalAbelianExtension_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:28:29.341481+00:00
-- url     : https://prove2.me/theorems/08c768fd-8914-5872-9393-1a53a54f2f10
-- title:
--   Rational Symbol: mem maximal Abelian Extension of pow eq one
-- statement:
--   The Rational Symbol construction uses the mem maximal Abelian Extension of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L39-L45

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

theorem GroundTheory.Global.RationalSymbol.mem_maximalAbelianExtension_of_pow_eq_one {y : AlgebraicClosure (v.adicCompletion ℚ)}
    {n : ℕ} (hn : 0 < n) (hy : y ^ n = 1) :
    y ∈ LocalField.maximalAbelianExtension (v.adicCompletion ℚ)
      (AlgebraicClosure (v.adicCompletion ℚ)) := by sorry
