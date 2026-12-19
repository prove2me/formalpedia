-- Prove2me | solution 1 for Aird2026.thm_rank_M
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:22:28.346285+00:00
-- url     : https://prove2.me/submissions/0ac38297-3e1f-4d23-9db2-a293fa554f32

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
import Theorems.hex_4a.hex_aa.Thm_Aird2026_mnm_diagonalizable
import Theorems.hex_e5.hex_d0.Thm_Aird2026_mnm_diagonal_mem_closure
set_option autoImplicit false
open Aird2026
open Matrix
open scoped MatrixGroups

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    mrank (Mnm n m) = grank (GLnm n m) + omega m := by
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨dp, hdp⟩ : ∃ dp : ℕ → Mnm n m, ∀ p, dp p =
      Matrix.diagonal (fun i : Fin n => if i.val = 0 then (p : ZMod m) else 1) := ⟨_, fun _ => rfl⟩
  have det_dp : ∀ p : ℕ, (dp p).det = (p : ZMod m) := by
    intro p
    rw [hdp, Matrix.det_diagonal]
    rw [Fintype.prod_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp
    · intro i hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
  have gen_top : Submonoid.closure (Set.range (Units.val : GLnm n m → Mnm n m) ∪
      ((fun p => dp p) '' (m.primeFactors : Set ℕ))) = ⊤ := by
    have e : ((fun p => dp p) '' (m.primeFactors : Set ℕ)) =
        ((fun p : ℕ => (Matrix.diagonal (fun i : Fin n => if i.val = 0 then (p : ZMod m) else 1) : Mnm n m)) '' (m.primeFactors : Set ℕ)) := by
      simp only [hdp]
    rw [e, eq_top_iff]
    intro A _
    obtain ⟨U, V, d, h⟩ := Aird2026.mnm_diagonalizable n m hm A
    have hA : A = ((U⁻¹ : GLnm n m) : Mnm n m) * Matrix.diagonal d * ((V⁻¹ : GLnm n m) : Mnm n m) := by
      calc A = ((U⁻¹ : GLnm n m) : Mnm n m) * ((U : Mnm n m) * A * (V : Mnm n m)) * ((V⁻¹ : GLnm n m) : Mnm n m) := by
            simp [← mul_assoc]
        _ = _ := by rw [h]
    rw [hA]
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl ⟨_, rfl⟩))
      (Aird2026.mnm_diagonal_mem_closure n m hn hm d)) (Submonoid.subset_closure (Or.inl ⟨_, rfl⟩))
  have units_gen : ∀ (S : Finset (Mnm n m)), Submonoid.closure (S : Set (Mnm n m)) = ⊤ →
      Subgroup.closure {g : GLnm n m | (g : Mnm n m) ∈ S} = ⊤ := by
    intro S hS
    have key : ∀ x ∈ Submonoid.closure (S : Set (Mnm n m)), ∀ g : GLnm n m, (g : Mnm n m) = x →
        g ∈ Subgroup.closure {g : GLnm n m | (g : Mnm n m) ∈ S} := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem x hx => intro g hg; exact Subgroup.subset_closure (by simpa [hg] using hx)
      | one => intro g hg; have : g = 1 := Units.ext hg; simp [this]
      | mul x y _ _ ihx ihy =>
        intro g hg
        have hu : IsUnit (x * y) := ⟨g, hg⟩
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
        have hxu : IsUnit x := (Matrix.isUnit_iff_isUnit_det x).2 (IsUnit.mul_iff.1 hu).1
        have hyu : IsUnit y := (Matrix.isUnit_iff_isUnit_det y).2 (IsUnit.mul_iff.1 hu).2
        obtain ⟨gx, hgx⟩ := hxu
        obtain ⟨gy, hgy⟩ := hyu
        have : g = gx * gy := Units.ext (by simp [hg, hgx, hgy])
        rw [this]
        exact Subgroup.mul_mem _ (ihx gx hgx) (ihy gy hgy)
    rw [eq_top_iff]
    intro g _
    exact key g.1 (hS ▸ Submonoid.mem_top _) g rfl
  have cdet_dp : ∀ (p q : ℕ) (hq : q.Prime) (hqm : q ∣ m),
      (ZMod.castHom hqm (ZMod q)) ((dp p).det) = (p : ZMod q) := by
    intro p q hq hqm
    rw [det_dp]; simp
  have lower_nonunit : ∀ (S : Finset (Mnm n m)), Submonoid.closure (S : Set (Mnm n m)) = ⊤ →
      ∀ (p : ℕ) (hp : p ∈ m.primeFactors),
      ∃ s ∈ S, ¬ IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)) s.det) ∧
        ∀ q (hq : q ∈ m.primeFactors), q ≠ p →
          IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)) s.det) := by
    intro S hS p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have key : ∀ x ∈ Submonoid.closure (S : Set (Mnm n m)),
        (∀ q (hq : q ∈ m.primeFactors), q ≠ p →
          IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)) x.det)) →
        ¬ IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)) x.det) →
        ∃ s ∈ S, ¬ IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)) s.det) ∧
        ∀ q (hq : q ∈ m.primeFactors), q ≠ p →
          IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)) s.det) := by
      intro x hx
      induction hx using Submonoid.closure_induction with
      | mem x hx => intro h1 h2; exact ⟨x, hx, h2, h1⟩
      | one => intro _ h2; exact absurd (by rw [Matrix.det_one, map_one]; exact isUnit_one) h2
      | mul x y _ _ ihx ihy =>
        intro h1 h2
        have h1' : ∀ q (hq : q ∈ m.primeFactors), q ≠ p →
            IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)) x.det) ∧
            IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hq) (ZMod q)) y.det) := by
          intro q hq hqp
          have := h1 q hq hqp
          rw [Matrix.det_mul, map_mul] at this
          exact IsUnit.mul_iff.1 this
        by_cases hx' : IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)) x.det)
        · have hy' : ¬ IsUnit ((ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)) y.det) := by
            intro hy
            apply h2
            rw [Matrix.det_mul, map_mul]
            exact hx'.mul hy
          exact ihy (fun q hq hqp => (h1' q hq hqp).2) hy'
        · exact ihx (fun q hq hqp => (h1' q hq hqp).1) hx'
    refine key (dp p) (hS ▸ Submonoid.mem_top _) ?_ ?_
    · intro q hq hqp
      have hqq : q.Prime := Nat.prime_of_mem_primeFactors hq
      rw [cdet_dp p q hqq _]
      rw [ZMod.isUnit_iff_coprime]
      exact (Nat.coprime_primes hpp hqq).2 (Ne.symm hqp)
    · rw [cdet_dp p p hpp _]
      haveI := Fact.mk hpp
      simp
  have grank_le : ∀ {G : Type} [Group G] (T : Finset G), Subgroup.closure (T : Set G) = ⊤ →
      grank G ≤ T.card := fun T hT => Nat.sInf_le ⟨T, rfl, hT⟩
  have lower_bound : ∀ (S : Finset (Mnm n m)), Submonoid.closure (S : Set (Mnm n m)) = ⊤ →
      grank (GLnm n m) + omega m ≤ S.card := by
    intro S hS
    classical
    have hfin : Fintype (GLnm n m) := Fintype.ofFinite _
    set T : Finset (GLnm n m) := Finset.univ.filter (fun g => (g : Mnm n m) ∈ S) with hT
    have h1 : grank (GLnm n m) ≤ T.card :=
      grank_le T (by simpa [hT] using units_gen S hS)
    have h2 : T.card ≤ (S.filter IsUnit).card := by
      refine Finset.card_le_card_of_injOn (Units.val : GLnm n m → Mnm n m) ?_ ?_
      · intro g hg
        simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg
        simp [hg]
      · intro a _ b _ h; exact Units.ext h
    have h3 : omega m ≤ (S.filter (fun s => ¬ IsUnit s)).card := by
      unfold omega
      choose! f hfS hf1 hf2 using fun p (hp : p ∈ m.primeFactors) => lower_nonunit S hS p hp
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro p hp
        have hp' : p ∈ m.primeFactors := hp
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        refine ⟨hfS p hp', ?_⟩
        intro hu
        apply hf1 p hp'
        have := (Matrix.isUnit_iff_isUnit_det _).1 hu
        exact this.map _
      · intro a ha b hb hab
        by_contra hne
        have ha' : a ∈ m.primeFactors := ha
        have hb' : b ∈ m.primeFactors := hb
        have := hf2 b hb' a ha' hne
        rw [← hab] at this
        exact hf1 a ha' this
    have h4 : (S.filter IsUnit).card + (S.filter (fun s => ¬ IsUnit s)).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    omega
  have gl_mclosure : ∀ (T : Set (GLnm n m)), Subgroup.closure T = ⊤ → Submonoid.closure T = ⊤ := by
    intro T hT
    rw [eq_top_iff]
    intro g hg0
    clear hg0
    have : g ∈ Subgroup.closure T := hT ▸ Subgroup.mem_top g
    induction this using Subgroup.closure_induction with
    | mem x hx => exact Submonoid.subset_closure hx
    | one => exact Submonoid.one_mem _
    | mul x y _ _ hx hy => exact Submonoid.mul_mem _ hx hy
    | inv x _ hx =>
      have : x⁻¹ = x ^ (orderOf x - 1) := by
        have h0 : 0 < orderOf x := orderOf_pos x
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel h0, pow_orderOf_eq_one]
      rw [this]
      exact Submonoid.pow_mem _ hx _
  have upper_bound : ∃ S : Finset (Mnm n m), S.card ≤ grank (GLnm n m) + omega m ∧
      Submonoid.closure (S : Set (Mnm n m)) = ⊤ := by
    classical
    have hfin : Fintype (GLnm n m) := Fintype.ofFinite _
    have hne : {k : ℕ | ∃ S : Finset (GLnm n m), S.card = k ∧ Subgroup.closure (S : Set (GLnm n m)) = ⊤}.Nonempty :=
      ⟨_, Finset.univ, rfl, by simp⟩
    obtain ⟨T, hTc, hT⟩ := Nat.sInf_mem hne
    refine ⟨T.image (Units.val : GLnm n m → Mnm n m) ∪ m.primeFactors.image (fun p => dp p), ?_, ?_⟩
    · calc _ ≤ (T.image (Units.val : GLnm n m → Mnm n m)).card + (m.primeFactors.image (fun p => dp p)).card :=
            Finset.card_union_le _ _
        _ ≤ T.card + m.primeFactors.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = _ := by rw [hTc]; rfl
    · have hTm := gl_mclosure (T : Set (GLnm n m)) hT
      rw [eq_top_iff, ← gen_top, Submonoid.closure_le]
      intro x hx
      rcases hx with ⟨g, rfl⟩ | ⟨p, hp, rfl⟩
      · have hg : g ∈ Submonoid.closure (T : Set (GLnm n m)) := hTm ▸ Submonoid.mem_top g
        induction hg using Submonoid.closure_induction with
        | mem t ht =>
          apply Submonoid.subset_closure
          simp only [Finset.coe_union, Finset.coe_image]
          exact Or.inl ⟨t, ht, rfl⟩
        | one => simpa using Submonoid.one_mem _
        | mul x y _ _ hx hy => simpa using Submonoid.mul_mem _ hx hy
      · apply Submonoid.subset_closure
        simp only [Finset.coe_union, Finset.coe_image]
        exact Or.inr ⟨p, hp, rfl⟩
  apply le_antisymm
  · obtain ⟨S, hc, hS⟩ := upper_bound
    exact le_trans (Nat.sInf_le ⟨S, rfl, hS⟩) hc
  · have hne : {k : ℕ | ∃ S : Finset (Mnm n m), S.card = k ∧ Submonoid.closure (S : Set (Mnm n m)) = ⊤}.Nonempty :=
      ⟨_, Finset.univ, rfl, by
        rw [eq_top_iff]; intro x _; exact Submonoid.subset_closure (by simp)⟩
    obtain ⟨S, hSc, hS⟩ := Nat.sInf_mem hne
    unfold mrank
    rw [← hSc]
    exact lower_bound S hS
