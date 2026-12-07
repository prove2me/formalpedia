-- Prove2me | Theorems.hex_27.hex_46.Thm_UpperTheory_V_Ws_Chn_ps_zero
-- name    : UpperTheory.V.Ws.Chn.ps_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:14:21.65635+00:00
-- url     : https://prove2.me/theorems/274688e0-579f-5a4c-8250-68cb9349dd6e
-- title:
--   Chn: ps zero
-- statement:
--   The Chn construction uses the ps zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ChainBetweenPairs.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ChainBetweenPairs.lean#L34-L38

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Chn
variable {O Γ k : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [Field k] {Φ : Fr O Γ} {a : O →+* k}

theorem UpperTheory.V.Ws.Chn.ps_zero {P : PD Φ.ι Γ k} (h : Φ.IsRes a P) (hs : Supp nP P.r) {g : Γ} (h0 : P.r g 2 0 = 0) : P.r g 3 1 = 0 := by sorry
