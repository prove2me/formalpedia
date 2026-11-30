-- Prove2me | Theorems.hex_12.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ros_pow
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.ros_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:04:39.542586+00:00
-- url     : https://prove2.me/theorems/12db1167-44ac-4fbd-b3a2-7ba4576763b2
-- title:
--   DVR: ros pow
-- statement:
--   The DVR construction uses the ros pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEPf.lean#L88-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEPf.lean#L88-L106

import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}

theorem ReciprocityTheory.ChartRestriction.G.DVR.ros_pow (hG : GlobalFnsSt) (f g : D.P.A ⟶ D.P.A) [IsMonHom f] [IsMonHom g]
    (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A f g) rosatiε)) (hu : u.IsGen)
    (n : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (zero2 D.P.A)) (LB.oneGen D.P.L)) {T : Over (Sp R)} {z : T.left}
    {J} (hJ : Good D.P.L z J) (a m x : T ⟶ D.P.A) (k : ℕ) :
    val₂ u z J (a * m ^ k) x * cubN (th D z J) k a m (x ≫ g) =
      cubN (th D z J) k (a ≫ f) (m ≫ f) x * val₂ u z J a x * val₂ u z J m x ^ k := by sorry
