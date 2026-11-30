-- Prove2me | Theorems.hex_05.hex_3f.Thm_UpperTheory_V_Ws_chainMap
-- name    : UpperTheory.V.Ws.chainMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:48.098957+00:00
-- url     : https://prove2.me/theorems/053f0abf-915d-5d1f-9ac9-f5a5ed7b33c0
-- title:
--   Ws: chain Map
-- statement:
--   The Ws construction uses the chain Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/ChainMap.lean#L76-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/ChainMap.lean#L76-L120

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.chainMap :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (Φ : Fr O Γ) {k k' : Type} [Field k] [Field k'] (a : O →+* k) (j : k →+* k') (c : PD Φ.ι Γ k),
      (Φ.IsRes (j.comp a) (c.map j) ↔ Φ.IsRes a c) ∧ (Φ.Good (j.comp a) (c.map j) ↔ Φ.Good a c) ∧ Function.Injective fun c : PD Φ.ι Γ k => c.map j := by sorry
