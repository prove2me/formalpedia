-- Prove2me | Theorems.hex_1e.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_vtOver_pull
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.vtOver_pull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:01.766738+00:00
-- url     : https://prove2.me/theorems/1e419ec3-0c00-486f-b7f7-38e41760d06f
-- title:
--   Tor: vt Over pull
-- statement:
--   The Tor construction uses the vt Over pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean#L264-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean#L264-L288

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
variable [IsCommMonObj A]

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.vtOver_pull (L : RigLB A) (N : ℕ) {T T' : Over S} (σ : T' ⟶ T) {ok : (T ⟶ A) → Prop}
    {ok' : (T' ⟶ A) → Prop} (hok : ∀ x, ok x → ok' (σ ≫ x)) {s : LB.Sec (LPow A L.L 1 T)}
    {s' : LB.Sec (LPow A L.L 1 T')} {t : T ⟶ A} {F : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T)}
    {F' : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T')}
    (hs : IsPullSec A L.L 1 (σ ▷ A) (whiskerRight_snd σ A) s s')
    (hF : IsPullSec A L.L ((N : ℤ) ^ 2) (σ ▷ A) (whiskerRight_snd σ A) F F') (h : VtOver L N ok s t F) :
    VtOver L N ok' s' (σ ≫ t) F' := by sorry
