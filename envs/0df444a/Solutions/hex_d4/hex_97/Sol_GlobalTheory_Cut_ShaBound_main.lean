-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:30.998217+00:00
-- url     : https://prove2.me/submissions/e136672b-719e-4b1f-8a87-1b8990a17fdc

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Theorems.hex_48.hex_92.Thm_GlobalTheory_Cut_ShaBound_length_le
import Theorems.hex_9f.hex_1f.Thm_GlobalTheory_Cut_ShaBound_exists_coord
import Theorems.hex_8c.hex_1c.Thm_GlobalTheory_Cut_ShaBound_twG_apply
import Theorems.hex_39.hex_f2.Thm_GlobalTheory_Cut_ShaBound_exists_toSha
import Theorems.hex_f4.hex_91.Thm_GlobalTheory_Cut_ShaBound_cob_of_bridge
import Theorems.hex_f3.hex_50.Thm_GlobalTheory_Cut_ShaBound_WKG_scalar
import Theorems.hex_f0.hex_a4.Thm_GlobalTheory_Cut_ShaBound_chiRatO_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.Cut.ShaBound
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (c : ℕ) (C : Submodule (D.nd.O i) (GE D.nd → KOG (D.nd.O i) 1)), C ≤ Z1 (WKG (chiRatO D.nd i c)) → 2 ≤ c → c ≤ D.R.t → (∀ f ∈ C, ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)), locFun i (chiRatO D.nd i c) w hw f ∈ BD (Br.locLat D.nbr i w hw (chiRatO D.nd i c))) → (∀ v, v ∉ placesOver D.host.E (D.nd.l i) → resIne i C v = ⊥) → Module.length (D.nd.O i) ↥C ≤ lenCob i (chiRatO D.nd i c) (C) + lenQ i ((D.nd.l i : ℕ) : D.nd.O i) * Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) ((c - 1 : ℕ) : ℤ) := by
  intro D i c C hZ h2 ht hloc hine
  obtain ⟨p, hp, hps⟩ := exists_coord (l := D.nd.l i) (D.nd.O i)
  have hact : ∀ g x j, p (WKG (chiRatO D.nd i c) g x) j =
      twG (D.nd.ldat (D.nd.l i)) ((c - 1 : ℕ) : ℤ) g (p x j) := by
    intro g x j
    rw [WKG_scalar, chiRatO_apply D i c (by omega) ht, hps, twG_apply]
    rfl
  let a : Fin (finrank ℤ_[D.nd.l i] (D.nd.O i)) → (↥C →ₗ[ℤ_[D.nd.l i]] (GE D.nd → QZ (D.nd.l i))) := fun j =>
    { toFun := fun f g => p (f.1 g) j
      map_add' := fun f f' => funext fun g => congrFun (p.map_add (f.1 g) (f'.1 g)) j
      map_smul' := fun z f => funext fun g => by
        rw [← algebraMap_smul (D.nd.O i) z f]
        exact congrFun (hps z (f.1 g)) j }
  have ha : ∀ j x, LocTriv (D.nd.ldat (D.nd.l i)) ((c - 1 : ℕ) : ℤ) D.nd.plOm (a j x) := by
    intro j f
    refine ⟨⟨(continuous_of_discreteTopology (f := fun y => p y j)).comp (hZ f.2).1, fun g h => ?_⟩,
      fun v hv g hg => ?_, fun w hw => ?_⟩
    · show p (f.1 (g * h)) j = p (f.1 g) j + twG _ _ g (p (f.1 h) j)
      rw [(hZ f.2).2, map_add, Pi.add_apply, hact]
    · have h0 : LinearMap.funLeft (D.nd.O i) (KOG (D.nd.O i) 1) Subtype.val f.1 ∈ resIne i C v :=
        ⟨f.1, f.2, rfl⟩
      rw [hine v hv, Submodule.mem_bot] at h0
      have h1 : f.1 g = 0 := congrFun h0 ⟨g, hg⟩
      show p (f.1 g) j = 0
      rw [h1, map_zero]
      rfl
    · obtain ⟨m, hm⟩ := cob_of_bridge (D.nbr i w hw) ((chiRatO D.nd i c).comp (decS D.nd w))
        (fun g => f.1 g.1) (hloc f.1 f.2 w hw)
      refine ⟨p m j, fun g hg => ?_⟩
      have h1 : f.1 g = WKG (chiRatO D.nd i c) g m - m := hm ⟨g, hg⟩
      show p (f.1 g) j = _
      rw [h1, map_sub, Pi.sub_apply, hact]
  choose Ψ hΨ using fun j => exists_toSha (a j) (ha j)
  have key := length_le (l := D.nd.l i) (D.nd.O i)
    ((ReciprocityTheory.Gal.B1 (WKG (chiRatO D.nd i c))).comap C.subtype) (LinearMap.pi Ψ) (fun f hf => by
      choose m hm using fun j => hΨ j f (congrFun hf j)
      obtain ⟨y, rfl⟩ := hp.2 m
      refine (mem_coboundaries1 _ _).2 ⟨y, fun g => hp.1 (funext fun j => ?_)⟩
      rw [map_sub, Pi.sub_apply, hact]
      exact hm j g)
  refine key.trans (add_le_add (le_of_eq ?_) le_rfl)
  have e := Submodule.equivMapOfInjective C.subtype C.subtype_injective
    ((ReciprocityTheory.Gal.B1 (WKG (chiRatO D.nd i c))).comap C.subtype)
  rw [Submodule.map_comap_subtype] at e
  exact e.length_eq
end GlobalTheory.Cut.ShaBound
