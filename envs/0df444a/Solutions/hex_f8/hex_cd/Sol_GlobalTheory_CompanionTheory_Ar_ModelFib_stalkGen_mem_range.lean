-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ModelFib.stalkGen_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:40:57.280914+00:00
-- url     : https://prove2.me/submissions/86abdfcc-074a-42db-85f2-9d7bbc09beb9

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteDvrDominatingValuationStatement
import Definitions.hex_b6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricPowerFreeFunctorialStatement
import Definitions.hex_83.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PelUniformisedGeometricFreeStatement
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_5a.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_91.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelFibresPowerFree
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_ModelFib_exists_specializes_of_dense
import Theorems.hex_4d.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_ModelFib_closure_mem_irreducibleComponents
import Theorems.hex_c3.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_ModelFib_stalkGen_specializes
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_ModelFib_stalkGen_generises
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ModelFib
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.ModelFib
theorem _root_.solution [IsNoetherianRing O] (Y : Model Xo c β) (hd : Dense (Set.range Y.j)) (z : Y.X)
    [IsDomain (Y.X.presheaf.stalk z)] : ∃ w, Y.j w = stalkGen Y.X z := by
  have hprop : IsProper Y.s := by
    obtain ⟨N, i, hi, e⟩ := Y.proj
    have := isProper_str O N
    rw [← e]; infer_instance
  have : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.s
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.s
  have : IsNoetherian Y.X := {}
  have hq : IsProper (pullback.snd Y.s (spMap β)) := inferInstance
  have : IsLocallyNoetherian (pullback Y.s (spMap β)) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd Y.s (spMap β))
  have : CompactSpace ↥(pullback Y.s (spMap β) : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd Y.s (spMap β))
  have : IsNoetherian (pullback Y.s (spMap β)) := {}
  have ha1 := stalkGen_specializes Y.X z
  have ha2 := stalkGen_generises Y.X z
  obtain ⟨u, ⟨w₀, rfl⟩, hau⟩ := exists_specializes_of_dense hd (closure_mem_irreducibleComponents ha1 ha2)
  have hjs : ∀ y : ↥(pullback Y.s (spMap β) : Scheme.{0}), Y.s (pullback.fst Y.s (spMap β) y) = (spMap β) (pullback.snd Y.s (spMap β) y) := fun y => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  let pt : Sp c.F := pullback.snd Y.s (spMap β) (Y.jQ w₀)
  have hpt : ∀ x : Sp c.F, x = pt := fun x => Subsingleton.elim (α := PrimeSpectrum c.F) x pt
  have hP : ∀ w, Y.s (Y.j w) = (spMap β) pt := fun w => by
    have : Y.j w = pullback.fst Y.s (spMap β) (Y.jQ w) := by
      show (Y.jQ ≫ pullback.fst _ _) w = _
      rw [Scheme.Hom.comp_apply]
    rw [this, hjs, hpt (pullback.snd Y.s (spMap β) (Y.jQ w))]
  have hs : ∀ x, (spMap β) pt ⤳ Y.s x := fun x => by
    have h1 : Y.s x ∈ closure {(spMap β) pt} :=
      map_mem_closure Y.s.continuous (hd x) (by rintro _ ⟨w, rfl⟩; exact hP w)
    exact specializes_iff_mem_closure.mpr h1
  have hsa : Y.s (stalkGen Y.X z) = (spMap β) pt := by
    have h1 := hau.map Y.s.continuous
    rw [hP] at h1
    exact (h1.antisymm (hs _)).eq
  obtain ⟨y, hy1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y.s) (g := spMap β) _ pt hsa
  have hC : IsIrreducible (irreducibleComponent y) := isIrreducible_irreducibleComponent
  have hgC : closure {hC.genericPoint} = irreducibleComponent y :=
    hC.isGenericPoint_genericPoint_closure.trans isClosed_irreducibleComponent.closure_eq
  have hgy : hC.genericPoint ⤳ y := specializes_iff_mem_closure.mpr (by rw [hgC]; exact mem_irreducibleComponent)
  have hfg := hgy.map (pullback.fst Y.s (spMap β)).continuous
  rw [hy1] at hfg
  have hfe : pullback.fst Y.s (spMap β) hC.genericPoint = stalkGen Y.X z :=
    (hfg.antisymm (ha2 _ (hfg.trans ha1))).eq
  obtain ⟨_, ⟨w, rfl⟩, hgu⟩ := exists_specializes_of_dense Y.jQ_dense
    (by rw [hgC]; exact irreducibleComponent_mem_irreducibleComponents y)
  have := Y.jQ_open
  obtain ⟨w', hw'⟩ := hgu.mem_open Y.jQ.isOpenEmbedding.isOpen_range ⟨w, rfl⟩
  refine ⟨w', ?_⟩
  show (Y.jQ ≫ pullback.fst _ _) w' = _
  rw [Scheme.Hom.comp_apply, hw', hfe]
end GlobalTheory.CompanionTheory.Ar.ModelFib
