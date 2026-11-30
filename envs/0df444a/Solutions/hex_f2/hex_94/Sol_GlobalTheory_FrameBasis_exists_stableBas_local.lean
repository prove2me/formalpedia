-- Prove2me | solution 1 for GlobalTheory.FrameBasis.exists_stableBas_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:48:08.441682+00:00
-- url     : https://prove2.me/submissions/87219570-d777-4524-9339-61ce9bf5c130

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Theorems.hex_27.hex_3f.Thm_GlobalTheory_FrameBasis_exists_stableBas_of_pullback
import Theorems.hex_ac.hex_92.Thm_GlobalTheory_FrameBasis_exists_stableBas_polAV
import Theorems.hex_1b.hex_5b.Thm_GlobalTheory_isOpen_connectedComponent_of_noetherianSpace
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_86.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_kTriv_pull
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameBasis
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.FrameBasis
theorem _root_.solution (hS : SecBaseChangeAnySt) {Z : Scheme.{0}} [IsLocallyNoetherian Z] (t : SAB H Z)
    (hp : IsProper t.G.hom) (hA : RelAmple t.G t.PP.L) (hK : KTriv t.G t.PP.L) (n : ℕ) (hn : 1 ≤ n) (p : Z) :
    ∃ (T₀ : Over Z) (m : ℕ) (e : Fin m → SecM t.G t.PP.L n T₀), IsOpenImmersion T₀.hom ∧
      p ∈ Set.range T₀.hom ∧ StableBas e := by
  obtain ⟨U, hU, hc, -⟩ := exists_isAffineOpen_mem_and_subset (X := Z) (U := ⊤) (x := p) trivial
  have : IsAffine U := hU
  have : IsNoetherian U := {}
  let C : U.toScheme.Opens := ⟨connectedComponent (⟨p, hc⟩ : U), isOpen_connectedComponent_of_noetherianSpace _⟩
  have : ConnectedSpace C.toScheme := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let q : C.toScheme := ⟨⟨p, hc⟩, mem_connectedComponent⟩
  obtain ⟨t', ⟨m⟩⟩ : ∃ t' : SAB H C.toScheme, Nonempty (SABMap t' t (C.ι ≫ U.ι)) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (C.ι ≫ U.ι) t
    exact ⟨_, ⟨m⟩⟩
  have := t'.semi.smooth
  have := t'.semi.geomConnected
  obtain ⟨w, g, -⟩ := m.lin
  have am := relAmple_pull m.cart.1 t.PP.isLB t'.PP.isLB ((isGen_iff w).1 g) U hU (fun y => (C.ι y).2) hA
  have kt := kTriv_pull m.cart t.PP.isLB t'.PP.isLB ((isGen_iff w).1 g) hK
  have : ConnectedSpace t'.G.left := GeometricallyConnected.connectedSpace t'.G.hom t'.G.hom.isOpenMap
  obtain ⟨d, hd⟩ := exists_dim_of_preconnected t'.G.hom (eSec t'.G q)
  obtain ⟨-, ws, gs', -⟩ := t'.sym
  let P : PolAV C.toScheme :=
    { A := t'.G, g := d, smoothDim := hd, L := t'.PP.L, isLB := t'.PP.isLB, ample := am, ktriv := kt
      isAb := ⟨inferInstance, inferInstance, MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 hp, ‹_›⟩
      rigid := ⟨t'.PP.rig, t'.PP.rigGen⟩
      sym := fun _ => ⟨⊤, trivial, gen_of_iso ((isGen_iff ws).1 gs') _⟩ }
  obtain ⟨V, hV, e, he⟩ := exists_stableBas_polAV hS P n hn q
  obtain ⟨e', he'⟩ := exists_stableBas_of_pullback m.cart.1 ((isGen_iff w).1 g) t.PP.isLB t'.PP.isLB e he
  exact ⟨_, _, e', inferInstanceAs (IsOpenImmersion ((V.ι ≫ 𝟙 _) ≫ C.ι ≫ U.ι)), ⟨⟨q, hV⟩, rfl⟩, he'⟩
end GlobalTheory.FrameBasis
