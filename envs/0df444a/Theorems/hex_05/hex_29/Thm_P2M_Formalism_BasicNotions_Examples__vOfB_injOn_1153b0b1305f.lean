-- Prove2me | Theorems.hex_05.hex_29.Thm_P2M_Formalism_BasicNotions_Examples__vOfB_injOn_1153b0b1305f
-- name    : P2M_Formalism_BasicNotions_Examples__vOfB_injOn_1153b0b1305f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:54:46.16286+00:00
-- url     : https://prove2.me/theorems/05298c02-cf41-4c20-a1e5-e50b3e245faa
-- title:
--   P2 M Formalism Basic Notions Examples  v Of B inj On 1153b0b1305f: P2 M Formalism Basic Notions Examples  v Of B inj On 1153b0b1305f
-- statement:
--   The P2 M Formalism Basic Notions Examples  v Of B inj On 1153b0b1305f construction uses the P2 M Formalism Basic Notions Examples  v Of B inj On 1153b0b1305f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L80-L84

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
variable (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (rOf : D.what₂.Word → ℕ → ℕ)
  (B : D.what₂.Word → ℕ → Set (HH D))
variable (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))

theorem P2M_Formalism_BasicNotions_Examples__vOfB_injOn_1153b0b1305f
    (hB : ∀ t ∈ B u (D.what₂.places.resChar w), ∀ t' ∈ B u (D.what₂.places.resChar w), ∀ i : ℕ,
      t' = t + i • hP D (D.what₂.places.resChar w) → t' = t) :
    Set.InjOn (vOfB D h0 rOf B u w h) (B u (D.what₂.places.resChar w)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«vOfB_injOn» := P2M_Formalism_BasicNotions_Examples__vOfB_injOn_1153b0b1305f
