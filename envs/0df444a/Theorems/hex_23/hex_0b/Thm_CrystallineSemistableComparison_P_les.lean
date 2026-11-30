-- Prove2me | Theorems.hex_23.hex_0b.Thm_CrystallineSemistableComparison_P_les
-- name    : CrystallineSemistableComparison.P.les
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:08:18.916325+00:00
-- url     : https://prove2.me/theorems/230b646b-d521-5b98-b7b0-1299aa448812
-- title:
--   P: les
-- statement:
--   The P construction uses the les property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L212-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L212-L276

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison.CechClassBoundaries

theorem CrystallineSemistableComparison.P.les : ∀ {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R)) (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) (hg : ∀ n, Function.Surjective (g.f n)), ∃ δ : ∀ n, M.H n →ₗ[R] K.H (n + 1), (∀ n (y : L.X n) (x : K.X (n + 1)) hz hx, f.f (n + 1) x = L.d n y → δ n (M.cls (g.f n y) hz) = K.cls x hx) ∧ Function.Injective (f.mapH 0) ∧ (∀ n, Function.Exact (f.mapH n) (g.mapH n)) ∧ (∀ n, Function.Exact (g.mapH n) (δ n)) ∧ ∀ n, Function.Exact (δ n) (f.mapH (n + 1)) := by sorry
