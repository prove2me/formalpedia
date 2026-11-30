-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.globalSections_rank_one_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:37:29.552939+00:00
-- url     : https://prove2.me/submissions/1b1ee90d-45e1-4ee7-91f6-a1afa0218624

import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Theorems.hex_4c.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_globalSections_rank_one_local
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_86.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_kTriv_pull
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {B : Type} [CommRing B]
  {b : Base l B} {X : Scheme.{0}} {s : X ⟶ Sp B}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hT : SecTwistSt) (o : Obj D l b s) {R : Type} [CommRing R] [IsLocalRing R] {x : Sp R ⟶ X} {t : SAB H (Sp R)}
    (m : SABMap t o.t x) : ∃ β : LB.Sec t.PP.L, ∀ σ : LB.Sec t.PP.L, ∃! a : R, ∀ i, σ.f i = constFn t.G.hom _ a * β.f i := by
  have := t.semi.smooth
  obtain ⟨w, gw', -⟩ := m.lin
  obtain ⟨U, hU, hp, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x (IsLocalRing.closedPoint R)) trivial
  have := t.semi.geomConnected
  have : ConnectedSpace (Sp R) :=
    { isPreconnected_univ := isPreconnected_of_forall (IsLocalRing.closedPoint R) fun y _ =>
        ⟨closure {y}, Set.subset_univ _, (IsLocalRing.specializes_closedPoint y).mem_closure, subset_closure rfl,
          isPreconnected_singleton.closure⟩
      toNonempty := ⟨IsLocalRing.closedPoint R⟩ }
  have : ConnectedSpace t.G.left := GeometricallyConnected.connectedSpace t.G.hom t.G.hom.isOpenMap
  obtain ⟨d, hd⟩ := exists_dim_of_preconnected t.G.hom (eSec t.G (IsLocalRing.closedPoint R))
  obtain ⟨-, ws, gs', -⟩ := t.sym
  exact globalSections_rank_one_local hT
    { A := t.G, g := d, smoothDim := hd, L := t.PP.L, isLB := t.PP.isLB
      ample := relAmple_pull m.cart.1 o.t.PP.isLB t.PP.isLB ((isGen_iff w).1 gw') U hU (fun y =>
        (congrArg (fun W => y ∈ W) (Scheme.preimage_eq_top_of_closedPoint_mem x hp)).mpr trivial) o.ample
      ktriv := kTriv_pull m.cart o.t.PP.isLB t.PP.isLB ((isGen_iff w).1 gw') o.ktriv
      isAb := ⟨inferInstance, inferInstance, MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 o.proper, ‹_›⟩
      rigid := ⟨t.PP.rig, t.PP.rigGen⟩
      sym := fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff ws).1 gs') _⟩ }
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
