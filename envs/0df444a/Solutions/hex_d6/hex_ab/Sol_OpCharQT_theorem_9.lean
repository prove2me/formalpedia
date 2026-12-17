-- Prove2me | solution 1 for OpCharQT.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:00:55.25176+00:00
-- url     : https://prove2.me/submissions/2d1a49fd-4558-43df-b910-dda1ae67651a

import Mathlib
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

open OpCharQT

theorem solution {T : Type*} [Semigroup T] [TopologicalSpace T] [ContinuousMul T]
    [CompactSpace T] [T2Space T] [Nonempty T] :
    (∃ R : Set T, IsMinimalRightIdealIn Set.univ R ∧ ∃ P ∈ R, P * P = P) ∧
    ∀ P : T, IsMinIdempotent Set.univ P →
      IsCompact (GP Set.univ P) ∧
      (∀ g ∈ GP Set.univ P, ∀ h ∈ GP Set.univ P, g * h ∈ GP Set.univ P) ∧
      (∀ g ∈ GP Set.univ P, P * g = g ∧ g * P = g) ∧
      ∃ inv : T → T, (∀ g ∈ GP Set.univ P, inv g ∈ GP Set.univ P ∧ g * inv g = P ∧
          inv g * g = P) ∧ ContinuousOn inv (GP Set.univ P) := by
  -- principal right ideals `x T`
  have hprinc : ∀ x : T, IsRightIdealIn Set.univ (Set.range (fun t : T => x * t)) := by
    intro x
    refine ⟨⟨x * x, x, rfl⟩, Set.subset_univ _, ?_⟩
    rintro _ ⟨t, rfl⟩ s _
    exact ⟨t * s, (mul_assoc x t s).symm⟩
  have hprinc_closed : ∀ x : T, IsClosed (Set.range (fun t : T => x * t)) := by
    intro x
    exact (isCompact_range (continuous_const.mul continuous_id)).isClosed
  have hsub_of_mem : ∀ R, IsRightIdealIn Set.univ R → ∀ x ∈ R,
      Set.range (fun t : T => x * t) ⊆ R := by
    rintro R hR x hx _ ⟨t, rfl⟩
    exact hR.2.2 x hx t (Set.mem_univ t)
  refine ⟨?_, ?_⟩
  · -- existence of a minimal right ideal with an idempotent
    set S : Set (Set T) := {R | IsRightIdealIn Set.univ R ∧ IsClosed R} with hS
    have hSne : (Set.univ : Set T) ∈ S :=
      ⟨⟨Set.univ_nonempty, subset_rfl, fun _ _ _ _ => Set.mem_univ _⟩, isClosed_univ⟩
    obtain ⟨R, -, hRmin⟩ := zorn_superset_nonempty S (by
      intro c hcS hchain hcne
      refine ⟨⋂₀ c, ⟨⟨?_, Set.subset_univ _, ?_⟩, isClosed_sInter (fun s hs => (hcS hs).2)⟩,
        fun s hs => Set.sInter_subset_of_mem hs⟩
      · have : Nonempty c := hcne.to_subtype
        apply IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        · intro s hs t ht
          rcases hchain.total hs ht with h | h
          · exact ⟨s, hs, subset_rfl, h⟩
          · exact ⟨t, ht, h, subset_rfl⟩
        · intro U hU
          exact (hcS hU).1.1
        · intro U hU
          exact (hcS hU).2.isCompact
        · intro U hU
          exact (hcS hU).2
      · intro x hx t _
        exact Set.mem_sInter.mpr (fun s hs => (hcS hs).1.2.2 x (hx s hs) t (Set.mem_univ t)))
      Set.univ hSne
    have hRS : R ∈ S := hRmin.prop
    have hRmin' : IsMinimalRightIdealIn Set.univ R := by
      refine ⟨hRS.1, ?_⟩
      intro R' hR' hR'R
      obtain ⟨x, hx⟩ := hR'.1
      have h1 : Set.range (fun t : T => x * t) ⊆ R' := hsub_of_mem R' hR' x hx
      have h2 : Set.range (fun t : T => x * t) ∈ S := ⟨hprinc x, hprinc_closed x⟩
      have h3 : R ⊆ Set.range (fun t : T => x * t) := hRmin.2 h2 (h1.trans hR'R)
      exact le_antisymm hR'R (h3.trans h1)
    refine ⟨R, hRmin', ?_⟩
    exact exists_idempotent_in_compact_subsemigroup (fun r => continuous_id.mul continuous_const)
      R hRS.1.1 hRS.2.isCompact (fun x hx y _ => hRS.1.2.2 x hx y (Set.mem_univ y))
  · -- the group `P T P`
    rintro P ⟨hPP, R, hRmin, hPR⟩
    have hGPeq : GP Set.univ P = Set.range (fun x : T => P * x * P) := by
      ext g
      simp only [GP, Set.mem_univ, true_and, Set.mem_setOf_eq, Set.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, rfl⟩
    have hGPc : IsCompact (GP Set.univ P) := by
      rw [hGPeq]
      exact isCompact_range ((continuous_const.mul continuous_id).mul continuous_const)
    have hmem : ∀ g, g ∈ GP Set.univ P ↔ ∃ x, g = P * x * P := by
      intro g
      simp [GP]
    have hmul : ∀ g ∈ GP Set.univ P, ∀ h ∈ GP Set.univ P, g * h ∈ GP Set.univ P := by
      intro g hg h hh
      obtain ⟨x, rfl⟩ := (hmem g).mp hg
      obtain ⟨y, rfl⟩ := (hmem h).mp hh
      exact (hmem _).mpr ⟨x * P * P * y, by simp only [mul_assoc]⟩
    have hunit : ∀ g ∈ GP Set.univ P, P * g = g ∧ g * P = g := by
      intro g hg
      obtain ⟨x, rfl⟩ := (hmem g).mp hg
      constructor
      · rw [← mul_assoc, ← mul_assoc, hPP]
      · rw [mul_assoc, hPP]
    have hGPR : ∀ g ∈ GP Set.univ P, g ∈ R := by
      intro g hg
      obtain ⟨x, rfl⟩ := (hmem g).mp hg
      rw [mul_assoc]
      exact hRmin.1.2.2 P hPR (x * P) (Set.mem_univ _)
    -- right inverses
    have hex : ∀ g ∈ GP Set.univ P, ∃ h ∈ GP Set.univ P, g * h = P := by
      intro g hg
      have hgR := hGPR g hg
      have hsub := hsub_of_mem R hRmin.1 g hgR
      have heq : Set.range (fun t : T => g * t) = R := hRmin.2 _ (hprinc g) hsub
      have hP : P ∈ Set.range (fun t : T => g * t) := heq ▸ hPR
      obtain ⟨s, hs⟩ := hP
      refine ⟨P * s * P, (hmem _).mpr ⟨s, rfl⟩, ?_⟩
      have hgP : g * P = g := (hunit g hg).2
      calc g * (P * s * P) = (g * P) * s * P := by simp only [mul_assoc]
        _ = g * s * P := by rw [hgP]
        _ = P := by simp only at hs; rw [hs, hPP]
    classical
    let inv : T → T := fun g => if hg : g ∈ GP Set.univ P then Classical.choose (hex g hg) else g
    have hinv : ∀ g ∈ GP Set.univ P, inv g ∈ GP Set.univ P ∧ g * inv g = P := by
      intro g hg
      have := Classical.choose_spec (hex g hg)
      simp only [inv, dif_pos hg]
      exact this
    have hinvl : ∀ g ∈ GP Set.univ P, inv g * g = P := by
      intro g hg
      obtain ⟨hh, hgh⟩ := hinv g hg
      obtain ⟨hk, hhk⟩ := hinv (inv g) hh
      have hgk : g = inv (inv g) := by
        calc g = g * P := (hunit g hg).2.symm
          _ = g * (inv g * inv (inv g)) := by rw [hhk]
          _ = (g * inv g) * inv (inv g) := by rw [mul_assoc]
          _ = P * inv (inv g) := by rw [hgh]
          _ = inv (inv g) := (hunit _ hk).1
      calc inv g * g = inv g * inv (inv g) := by rw [← hgk]
        _ = P := hhk
    have huniq : ∀ g ∈ GP Set.univ P, ∀ a ∈ GP Set.univ P, g * a = P → a = inv g := by
      intro g hg a ha hga
      calc a = P * a := (hunit a ha).1.symm
        _ = (inv g * g) * a := by rw [hinvl g hg]
        _ = inv g * (g * a) := by rw [mul_assoc]
        _ = inv g * P := by rw [hga]
        _ = inv g := (hunit _ (hinv g hg).1).2
    refine ⟨hGPc, hmul, hunit, inv, fun g hg => ⟨(hinv g hg).1, (hinv g hg).2, hinvl g hg⟩, ?_⟩
    -- continuity of the inverse
    intro g hg
    apply hGPc.tendsto_nhds_of_unique_mapClusterPt
    · exact Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => (hinv x hx).1)
    · intro a ha hcl
      apply huniq g hg a ha
      by_contra hne
      obtain ⟨U, V, hU, hV, hgaU, hPV, hUV⟩ := t2_separation hne
      have hpre : (fun p : T × T => p.1 * p.2) ⁻¹' U ∈ nhds (g, a) :=
        continuous_mul.continuousAt (hU.mem_nhds hgaU)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hpre
      have hfreq : ∃ᶠ x in nhdsWithin g (GP Set.univ P), inv x ∈ U₂ :=
        (mapClusterPt_iff_frequently.mp hcl) U₂ hU₂
      have hev1 : ∀ᶠ x in nhdsWithin g (GP Set.univ P), x ∈ U₁ := mem_nhdsWithin_of_mem_nhds hU₁
      have hev2 : ∀ᶠ x in nhdsWithin g (GP Set.univ P), x ∈ GP Set.univ P := self_mem_nhdsWithin
      have hev : ∀ᶠ x in nhdsWithin g (GP Set.univ P), x ∈ U₁ ∧ x ∈ GP Set.univ P :=
        hev1.and hev2
      obtain ⟨x, ⟨hx1, hxGP⟩, hx2⟩ := (hev.and_frequently hfreq).exists
      have hxU : x * inv x ∈ U := hsub (Set.mk_mem_prod hx1 hx2)
      rw [(hinv x hxGP).2] at hxU
      exact Set.disjoint_left.mp hUV hxU hPV
