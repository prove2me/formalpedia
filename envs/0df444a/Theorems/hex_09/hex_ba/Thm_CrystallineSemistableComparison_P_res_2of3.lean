-- Prove2me | Theorems.hex_09.hex_ba.Thm_CrystallineSemistableComparison_P_res_2of3
-- name    : CrystallineSemistableComparison.P.res_2of3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:18.209747+00:00
-- url     : https://prove2.me/theorems/09baa80a-05fa-52e5-974a-e8b650a666ff
-- title:
--   P: res 2of3
-- statement:
--   The P construction uses the res 2of3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L385-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L385-L474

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

theorem CrystallineSemistableComparison.P.res_2of3 : ∀ {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R)) (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) (hg : ∀ n, Function.Surjective (g.f n)) {A : Type t} {B : Type t'} {D : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [Module R A] [Module R B] [Module R D] (i : A →ₗ[R] B) (p : B →ₗ[R] D) (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p) (a : A →ₗ[R] K.X 0) (b : B →ₗ[R] L.X 0) (c : D →ₗ[R] M.X 0) (hab : ∀ x, b (i x) = f.f 0 (a x)) (hbc : ∀ x, c (p x) = g.f 0 (b x)) (hb : ∀ x, L.d 0 (b x) = 0) (s : R), (K.ResUpTo s a → M.ResUpTo s c → L.ResUpTo (s ^ 3) b) ∧ (L.ResUpTo s b → M.ResUpTo s c → K.ResUpTo (s ^ 3) a) ∧ (K.ResUpTo s a → L.ResUpTo s b → M.ResUpTo (s ^ 3) c) := by sorry
