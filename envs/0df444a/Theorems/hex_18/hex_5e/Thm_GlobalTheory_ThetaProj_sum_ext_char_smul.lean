-- Prove2me | Theorems.hex_18.hex_5e.Thm_GlobalTheory_ThetaProj_sum_ext_char_smul
-- name    : GlobalTheory.ThetaProj.sum_ext_char_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:01:43.773338+00:00
-- url     : https://prove2.me/theorems/185e574e-764c-5ec5-840a-b2e46d0326ba
-- title:
--   Theta Proj: sum ext char smul
-- statement:
--   The Theta Proj construction uses the sum ext char smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaSysFFMemFinitePerpProj.lean#L85-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaSysFFMemFinitePerpProj.lean#L85-L141

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ThetaProj

theorem GlobalTheory.ThetaProj.sum_ext_char_smul {o M A T : Type} [CommRing o] [IsDomain o] [AddCommGroup M] [Module o M]
    [AddCommGroup A] [AddCommGroup T] [Finite A] [Finite T] {N : ℕ} [NeZero N]
    (i : A →+ T) (p : T →+ A) (hp : ∀ a, p (i a) = a)
    (χ : AddChar (ZMod N) o) (hχ : ∀ a, χ a = 1 → a = 0) (ρ : T → M)
    (hρ : ∀ a u, (∀ ψ : T →+ ZMod N, ψ u = 0) → ρ (i a + u) = ρ (i a)) (c' : A →+ ZMod N) :
    Nat.card T = Nat.card A * Nat.card p.ker ∧
    ∑ᶠ c ∈ {c : T →+ ZMod N | c.comp i = c'}, ∑ᶠ t, χ (-c t) • ρ t
      = (Nat.card p.ker : o) • ∑ᶠ a, χ (-c' a) • ρ (i a) := by sorry
