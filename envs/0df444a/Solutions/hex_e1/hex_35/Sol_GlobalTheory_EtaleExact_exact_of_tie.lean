-- Prove2me | solution 1 for GlobalTheory.EtaleExact.exact_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:21:52.662269+00:00
-- url     : https://prove2.me/submissions/9267a18e-4012-48fd-86ad-4a1c52541bda

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Theorems.hex_57.hex_7a.Thm_P2M_GlobalTheory_EtaleExact_jD_map__a5a71ac458de
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_EtaleExact_eq_top_DD
import Theorems.hex_8d.hex_94.Thm_GlobalTheory_EtaleExact_span_range_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtaleExact
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)
namespace GlobalTheory.EtaleExact
theorem _root_.solution (hm : ∀ m : Ideal W.EE, m.IsMaximal → m.map E.ioE.toRingHom ≠ ⊤)
    (T Yt Z : LocLat G Qp LL O) (ι : LatHom T.L Yt.L) (π : LatHom Yt.L Z.L)
    (h : IsSESLat (Qp := Qp) ι π) :
    Function.Injective (W.map ι) ∧ Function.Exact (W.map ι) (W.map π) ∧
      Function.Surjective (W.map π) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  have hι : Function.Injective (latMap ι) := fun x y hxy =>
    Subtype.ext (h1 (congrArg Subtype.val hxy))
  have hπ : Function.Surjective (latMap π) := fun y => by
    obtain ⟨x, hx, hxy⟩ := h3 y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hex : Function.Exact (latMap ι) (latMap π) := fun x => by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (h4 x).1 (congrArg Subtype.val hx)
      exact ⟨⟨y, h5 y (hy ▸ x.2)⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((h4 _).2 ⟨y, rfl⟩)
  haveI := Z.L.free
  have hπR : Function.Surjective ((latMap π).baseChange RW) :=
    LinearMap.lTensor_surjective RW hπ
  have hexR : Function.Exact ((latMap ι).baseChange RW) ((latMap π).baseChange RW) :=
    lTensor_exact RW hex hπ
  have hιR : Function.Injective ((latMap ι).baseChange RW) := by
    obtain ⟨s, hs⟩ := (latMap π).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
    obtain ⟨r, hr⟩ : ∃ r, r ∘ₗ latMap ι = LinearMap.id :=
      ((hex.split_tfae hι hπ).out 0 1).1 (show ∃ s, latMap π ∘ₗ s = LinearMap.id from ⟨s, hs⟩)
    refine Function.LeftInverse.injective (g := r.baseChange RW) fun x => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
    rfl
  have hsurj : Function.Surjective (W.map π) := by
    rw [← LinearMap.range_eq_top]
    refine eq_top_DD E hm Z _ ?_
    rw [span_range_map, LinearMap.range_eq_top.2 hπR]
  have hcomp : ∀ x, W.map π (W.map ι x) = 0 := fun x => by
    apply E.jD_inj
    rw [jD_map', jD_map', map_zero]
    exact hexR.apply_apply_eq_zero _
  refine ⟨fun x y hxy => E.jD_inj T (hιR ?_), fun y => ⟨fun hy => ?_, ?_⟩, hsurj⟩
  · rw [← jD_map', ← jD_map', hxy]
  · haveI := (W.DD_free Z).1
    obtain ⟨s, hs⟩ := (W.map π).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
    have hs' : ∀ z, W.map π (s z) = z := fun z => LinearMap.congr_fun hs z
    have htop : LinearMap.range (W.map ι) ⊔ LinearMap.range s = ⊤ := by
      refine eq_top_DD E hm Yt _ ?_
      set U := Submodule.span RW (E.jD Yt '' ((LinearMap.range (W.map ι) ⊔ LinearMap.range s :
        Submodule W.EE (W.DD Yt)) : Set (W.DD Yt))) with hU
      have hk : LinearMap.ker ((latMap π).baseChange RW) ≤ U := by
        rw [LinearMap.exact_iff.1 hexR, ← span_range_map E]
        exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 le_sup_left))
      have hmap : U.map ((latMap π).baseChange RW) = ⊤ := by
        rw [eq_top_iff, ← E.jD_span Z, Submodule.span_le]
        rintro _ ⟨z, rfl⟩
        refine ⟨E.jD Yt (s z), Submodule.subset_span
          ⟨s z, Submodule.mem_sup_right ⟨z, rfl⟩, rfl⟩, ?_⟩
        rw [← jD_map', hs']
      have := Submodule.comap_map_eq ((latMap π).baseChange RW) U
      rw [hmap, Submodule.comap_top, sup_eq_left.2 hk] at this
      exact this.symm
    obtain ⟨_, ⟨t, rfl⟩, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := y))
    rw [map_add, hcomp, hs', zero_add] at hy
    exact ⟨t, by rw [hy, map_zero, add_zero]⟩
  · rintro ⟨x, rfl⟩
    exact hcomp x
end GlobalTheory.EtaleExact
