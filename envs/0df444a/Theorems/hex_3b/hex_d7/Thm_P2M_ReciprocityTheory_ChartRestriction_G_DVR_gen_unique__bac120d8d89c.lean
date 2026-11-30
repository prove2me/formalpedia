-- Prove2me | Theorems.hex_3b.hex_d7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_gen_unique__bac120d8d89c
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_gen_unique__bac120d8d89c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:58:33.520166+00:00
-- url     : https://prove2.me/theorems/3bd770db-6230-4ea8-a04c-21f0827f41fd
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR gen unique  bac120d8d89c: P2 M Reciprocity Theory Chart Restriction G DVR gen unique  bac120d8d89c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR gen unique  bac120d8d89c construction uses the P2 M Reciprocity Theory Chart Restriction G DVR gen unique  bac120d8d89c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEPf.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEPf.lean#L45-L52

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
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : LB A.left}

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_gen_unique__bac120d8d89c (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {K K' : Type} [Fintype K] [Fintype K']
    {φ : K → ((A ⊗ A).left ⟶ A.left)} {ε : K → ℤ} {φ' : K' → ((A ⊗ A).left ⟶ A.left)} {ε' : K' → ℤ}
    (hF : FormEq φ' ε' φ ε) {u : LB.Gen (LB.LinComb L φ ε)} {u' : LB.Gen (LB.LinComb L φ' ε')} (hu : u.IsGen)
    (hu' : u'.IsGen) (h : ∀ y J, Good L y J → val u (lift (1 : 𝟙_ (Over S) ⟶ A) (1 : 𝟙_ (Over S) ⟶ A)).left y J =
      val u' (lift (1 : 𝟙_ (Over S) ⟶ A) (1 : 𝟙_ (Over S) ⟶ A)).left y J) (Z : Scheme.{0}) (r : Z ⟶ (A ⊗ A).left) (z : Z)
    (J) (hJ : Good L z J) : val u r z J = val u' r z J := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«gen_unique₂» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_gen_unique__bac120d8d89c
