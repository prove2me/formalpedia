-- Prove2me | solution 1 for GlobalTheory.TypeInertia.inertial_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:15.990774+00:00
-- url     : https://prove2.me/submissions/5a7893e1-99ff-4e53-a941-9228422fd445

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Theorems.hex_04.hex_ee.Thm_GlobalTheory_TypeInertia_cont_mapRep
import Theorems.hex_cd.hex_fc.Thm_GlobalTheory_TypeInertia_potCrys_of
import Theorems.hex_10.hex_26.Thm_GlobalTheory_TypeInertia_cont_chiGL
import Theorems.hex_9f.hex_53.Thm_GlobalTheory_TypeInertia_monodromy_zero_of_deRham_character
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_TypeInertia_ySet_spec
import Theorems.hex_08.hex_ca.Thm_GlobalTheory_TypeInertia_ySet_card
import Theorems.hex_43.hex_61.Thm_GlobalTheory_TypeInertia_alg_mem_ySet
import Theorems.hex_f2.hex_0b.Thm_GlobalTheory_TypeInertia_root_mem_ySet
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_TypeInertia_inv_mem_image
import Theorems.hex_1f.hex_6f.Thm_GlobalTheory_TypeInertia_image_spec
import Theorems.hex_b3.hex_6a.Thm_GlobalTheory_TypeInertia_inePol_char
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_82.hex_1c.Thm_GlobalTheory_TypePlaceCover_place_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeInertia
variable {D : D7}
namespace GlobalTheory.TypeInertia
theorem _root_.solution : ∀ (D : D7) (P : Pend D), TypeLGC P → SumRepresentations.tie0 D → tiePH (D := D) → tieChi (D := D) →
  ∀ (i : D.nd.Loc) (k : Fin 2), D.nd.l i = D.host.g k →
  ∀ (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r →
  ∀ Xs : Set (D.nd.X i), TypeLocus P i k Xs →
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)),
  ∃ (Y : Finset (Fb (D.host.g k) (D.host.g_prime k))) (u : Fb (D.host.g k) (D.host.g_prime k)),
    u ∈ Y ∧ (∀ y ∈ Y, y ≠ 0 ∧ y ^ D.what₂.restRowsFiniteGroupCard = 1) ∧ Y.card ≤ D.R.nV + 1 ∧
    (∀ x ∈ Xs, Br.IsPotCrysW D.loc D.nbr i w hw (r x) ∧
      ∃ M : Multiset (Fb (D.host.g k) (D.host.g_prime k)), (∀ y ∈ M, y ∈ Y) ∧
        ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 w),
          D.naut.inePol (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) (r x)) w) σ =
            (M.map fun y => X - C (P.om k w y σ)).prod) ∧
    Br.IsPotCrysW D.loc D.nbr i w hw (chiGL i) ∧
      ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 w),
        D.naut.inePol (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) (chiGL i)) w) σ = X - C (P.om k w u σ) := by
  intro D P hLGC h0 hPH hChi i k hik r hr Xs hXs w hw
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  have hwk : w ∈ placesOver D.host.E (D.host.g k) := hik ▸ hw
  obtain ⟨v, hv⟩ := GlobalTheory.TypePlaceCover.place_cover D k w hwk
  obtain ⟨s, hs, hx⟩ := hXs
  obtain ⟨S, hS0, hSc, hSd, hSx⟩ : ∃ S : (ZMod (D.host.g k))[X], S ≠ 0 ∧ S.coeff 0 ≠ 0 ∧
      S.natDegree ≤ D.R.r ∧ ∀ x ∈ Xs, S = s v := by
    by_cases hne : Xs.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨PI, -, hτ⟩ := hx x0 hx0
      obtain ⟨τ, -, hl⟩ := hτ v
      obtain ⟨hm, hd, hc⟩ := (P.lz k).lab_spec τ
      rw [hl] at hm hd hc
      exact ⟨s v, hm.ne_zero, hc, hd.le, fun _ _ => rfl⟩
    · exact ⟨1, one_ne_zero, by rw [coeff_one_zero]; exact one_ne_zero,
        by rw [natDegree_one]; exact Nat.zero_le _, fun x hx => absurd ⟨x, hx⟩ hne⟩
  have hr1 : 1 ≤ D.R.r := by have := D.R.two_le_m; unfold Ranks.r; omega
  have hN : Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) ∣ D.what₂.restRowsFiniteGroupCard := by
    rw [D.nd.restN_card_levelGroup_eq]
    exact (dvd_pow_self _ (by unfold Ranks.f Ranks.n; positivity)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
  have hcard : D.R.r + 2 ≤ D.R.nV + 1 := by
    have := D.R.rank_add_five_le; unfold Ranks.nV; unfold Ranks.r at *; omega
  have hY := GlobalTheory.TypeInertia.ySet_spec hr1 hN hS0 hSc hSd (PairedCharacterCondition.chiJ D i k v)
  have hYc := GlobalTheory.TypeInertia.ySet_card hSd (PairedCharacterCondition.chiJ D i k v)
  obtain ⟨u, hu, hχ⟩ := hChi i k hik v
  have hcχ := GlobalTheory.TypeInertia.cont_chiGL (D := D) i
  have hpt : ∀ x ∈ Xs, ∃ ux : (ZMod (D.host.g k))ˣ, (ux = PairedCharacterCondition.chiJ D i k v ∨ ux = (PairedCharacterCondition.chiJ D i k v)⁻¹) ∧
      ∀ M : Multiset (Formalism.CyclotomicNorms.Fbar (D.host.g k)),
        ((w = D.naut.plGw k v ∧ M = Formalism.CyclotomicNorms.rootsBar (S * (X - C (ux : ZMod (D.host.g k))) ^ D.R.t)) ∨
          (IsConjPl D.host (D.naut.plGw k v) w ∧
            M = (Formalism.CyclotomicNorms.rootsBar (S * (X - C (ux : ZMod (D.host.g k))) ^ D.R.t)).map (·⁻¹))) →
        Br.IsPotCrysW D.loc D.nbr i w hw (r x) ∧
        ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 w),
          D.naut.inePol (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) (r x)) w) σ =
            (M.map fun y => X - C (P.om k w y σ)).prod := by
    intro x hxX
    obtain ⟨PI, hPI, hτ⟩ := hx x hxX
    obtain ⟨τ, hτk, hl⟩ := hτ v
    have hSv := hSx x hxX
    obtain ⟨ux, hux, hM⟩ := hLGC i k hik r hr x PI hPI v τ hτk (by rw [hl]; exact (hs v).1)
      (by rw [hl]; exact (hs v).2)
    refine ⟨ux, hux, fun M hMc => ?_⟩
    obtain ⟨hdR, hm0, hine⟩ := hM w M (by rw [hl, ← hSv]; exact hMc)
    exact ⟨GlobalTheory.TypeInertia.potCrys_of h0 hPH i w hw (r x) (hr x).1 hdR hm0, hine⟩
  have hchiQ : ∀ a : ZMod (D.host.g k), Br.IsdRW D.loc D.nbr i w hw (chiGL i) →
      D.naut.items₂ k w (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) (chiGL i)) w) = X - C a →
      Br.IsPotCrysW D.loc D.nbr i w hw (chiGL i) ∧
      ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 w),
        D.naut.inePol (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) (chiGL i)) w) σ =
          X - C (P.om k w (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) a) σ) := by
    intro a hdR hlab
    have hdRQ := ((hPH i w hw).2.1 1 (chiGL i) hcχ).2.1.2 hdR
    refine ⟨GlobalTheory.TypeInertia.potCrys_of h0 hPH i w hw _ hcχ hdRQ
      (GlobalTheory.TypeInertia.monodromy_zero_of_deRham_character h0 hPH i w hw _ (GlobalTheory.TypeInertia.cont_mapRep hPH i w hw _ hcχ) hdRQ), ?_⟩
    exact GlobalTheory.TypeInertia.inePol_char P k w hwk _ a hlab (D.naut.wdOf_dim i _ w)
  rcases hv with hfix | hconj
  · obtain ⟨hdR, hlab⟩ := (hχ w hw).1 hfix
    refine ⟨GlobalTheory.TypeInertia.ySet S (PairedCharacterCondition.chiJ D i k v), algebraMap _ _ (u : ZMod (D.host.g k)),
      GlobalTheory.TypeInertia.alg_mem_ySet S hu, hY, hYc.trans hcard, ?_, hchiQ _ hdR hlab⟩
    intro x hxX
    obtain ⟨ux, hux, hpx⟩ := hpt x hxX
    exact ⟨(hpx _ (Or.inl ⟨hfix, rfl⟩)).1, _, fun y hy => GlobalTheory.TypeInertia.root_mem_ySet hS0 hux _ hy,
      (hpx _ (Or.inl ⟨hfix, rfl⟩)).2⟩
  · obtain ⟨hdR, hlab⟩ := (hχ w hw).2 hconj
    refine ⟨(GlobalTheory.TypeInertia.ySet S (PairedCharacterCondition.chiJ D i k v)).image (·⁻¹),
      algebraMap _ _ ((u⁻¹ : (ZMod (D.host.g k))ˣ) : ZMod (D.host.g k)), ?_,
      GlobalTheory.TypeInertia.image_spec hY, Finset.card_image_le.trans (hYc.trans hcard), ?_, hchiQ _ hdR hlab⟩
    · rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact GlobalTheory.TypeInertia.inv_mem_image (GlobalTheory.TypeInertia.alg_mem_ySet S hu)
    · intro x hxX
      obtain ⟨ux, hux, hpx⟩ := hpt x hxX
      refine ⟨(hpx _ (Or.inr ⟨hconj, rfl⟩)).1, _, fun y hy => ?_, (hpx _ (Or.inr ⟨hconj, rfl⟩)).2⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      exact GlobalTheory.TypeInertia.inv_mem_image (GlobalTheory.TypeInertia.root_mem_ySet hS0 hux _ hz)
end GlobalTheory.TypeInertia
