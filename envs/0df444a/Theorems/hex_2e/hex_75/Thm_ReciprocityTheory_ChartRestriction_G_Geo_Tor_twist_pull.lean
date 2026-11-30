-- Prove2me | Theorems.hex_2e.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_pull
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.twist_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:58:52.749973+00:00
-- url     : https://prove2.me/theorems/2e7533f9-d8b1-4bd3-909e-2d96fc700ee6
-- title:
--   Tor: twist pull
-- statement:
--   The Tor construction uses the twist pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean#L142-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean#L142-L174

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.twist_pull {L : LB A.left} {T T' : Over S} (h : T' ⊗ A ⟶ T ⊗ A) (hh : h ≫ snd T A = snd T' A)
    {ψ : T ⊗ A ⟶ T ⊗ A} {m : T ⊗ A ⟶ A} {hm : ψ ≫ snd T A = m} {ψ' : T' ⊗ A ⟶ T' ⊗ A} {m' : T' ⊗ A ⟶ A}
    {hm' : ψ' ≫ snd T' A = m'} (hψ : ψ' ≫ h = h ≫ ψ) {a b : ℤ}
    {α : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, m.left] ![a, -b])}
    {α' : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T' A).left, m'.left] ![a, -b])}
    (hα : ∀ {Z : Scheme.{0}} (r : Z ⟶ (T' ⊗ A).left) (z : Z) (j : Fin 2 → L.ι),
      r z ∈ LB.wchart L ![(snd T' A).left, m'.left] j →
        gm r z (LB.wchart L ![(snd T' A).left, m'.left] j) (α'.s j) =
          gm (r ≫ h.left) z (LB.wchart L ![(snd T A).left, m.left] j) (α.s j))
    {s : LB.Sec (LPow A L b T)} {s₁ : LB.Sec (LPow A L a T)} {s' : LB.Sec (LPow A L b T')}
    {s₁' : LB.Sec (LPow A L a T')} (hs : PullRel L b h s s') (hs₁ : PullRel L a h s₁ s₁')
    (tw : IsTwistPull A L ψ m hm a b α s s₁) : IsTwistPull A L ψ' m' hm' a b α' s' s₁' := by sorry
