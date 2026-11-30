-- Prove2me | solution 1 for CountingLinExt33.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:14:19.317584+00:00
-- url     : https://prove2.me/submissions/c42380b8-aec9-4c32-b1ac-11dacb82bb7b

import Theorems.hex_ee.hex_dd.Thm_CountingLinExt33_ideals_antichains

open CountingLinExt33.Main
open CountingLinExt33

private noncomputable def antichainsIn {n : ℕ} (P : PartialOrder (Fin n))
    (U : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact U.powerset.filter (Antichain P)

private theorem mem_antichainsIn {n : ℕ} (P : PartialOrder (Fin n)) {U A : Finset (Fin n)} :
    A ∈ antichainsIn P U ↔ A ⊆ U ∧ Antichain P A := by
  classical
  simp [antichainsIn]

private theorem antichain_mono {n : ℕ} {P : PartialOrder (Fin n)} {A B : Finset (Fin n)}
    (hAB : A ⊆ B) (hB : Antichain P B) : Antichain P A :=
  fun x hx y hy => hB x (hAB hx) y (hAB hy)

private theorem count_antichains {n : ℕ} (P : PartialOrder (Fin n)) (U : Finset (Fin n)) :
    ∀ w : ℕ, (∀ A ∈ antichainsIn P U, A.card ≤ w) →
      ((antichainsIn P U).card : ℝ) ≤ (3 / 2 : ℝ) ^ U.card * (4 / 3 : ℝ) ^ w := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro w hw
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx⟩ := hU
      let V := U.erase x
      have hV : V ⊂ U := Finset.erase_ssubset hx
      have hcardV : V.card + 1 = U.card := Finset.card_erase_add_one hx
      have hxV : x ∉ V := Finset.notMem_erase _ _
      let inside := (antichainsIn P U).filter (fun A => x ∈ A)
      let outside := (antichainsIn P U).filter (fun A => x ∉ A)
      have hpartition : inside.card + outside.card = (antichainsIn P U).card :=
        Finset.card_filter_add_card_filter_not (fun A => x ∈ A)
      have hrestrict (A : Finset (Fin n)) (hA : A ∈ antichainsIn P V) :
          A ∈ antichainsIn P U := by
        obtain ⟨hsub, ha⟩ := (mem_antichainsIn P).1 hA
        exact (mem_antichainsIn P).2 ⟨hsub.trans (Finset.erase_subset x U), ha⟩
      have hout : outside.card ≤ (antichainsIn P V).card := by
        apply Finset.card_le_card_of_injOn id _ (fun _ _ _ _ h => h)
        intro A hA
        obtain ⟨hAU, hAn⟩ := Finset.mem_filter.1 hA
        obtain ⟨hsub, ha⟩ := (mem_antichainsIn P).1 hAU
        exact (mem_antichainsIn P).2 ⟨fun a ha' =>
          Finset.mem_erase.2 ⟨fun he => hAn (he ▸ ha'), hsub ha'⟩, ha⟩
      have hinj : (↑inside : Set (Finset (Fin n))).InjOn (fun A => A.erase x) := by
        intro A hA B hB he
        have hxa := (Finset.mem_filter.1 hA).2
        have hxb := (Finset.mem_filter.1 hB).2
        simpa only [Finset.insert_erase hxa, Finset.insert_erase hxb] using congrArg (insert x) he
      have hsingle : {x} ∈ antichainsIn P U := by
        apply (mem_antichainsIn P).2
        refine ⟨Finset.singleton_subset_iff.2 hx, ?_⟩
        intro a ha b hb
        rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
        exact @lt_irrefl _ P.toPreorder x
      have hwpos : 0 < w := Nat.succ_le_iff.1 (by simpa using hw {x} hsingle)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hwpos)
      by_cases hnear : ∃ y ∈ V, P.lt x y ∨ P.lt y x
      · obtain ⟨y, hy, hycomp⟩ := hnear
        let W := V.filter (fun z => ¬ P.lt x z ∧ ¬ P.lt z x)
        have hWV : W ⊆ V.erase y := by
          intro z hz
          obtain ⟨hzV, hzx, hxz⟩ := Finset.mem_filter.1 hz
          exact Finset.mem_erase.2 ⟨fun he => hycomp.elim (he ▸ hzx) (he ▸ hxz), hzV⟩
        have hW : W ⊂ U := lt_of_le_of_lt (Finset.filter_subset _ _) hV
        have hcardW : W.card ≤ (V.erase y).card := Finset.card_le_card hWV
        have hin : inside.card ≤ (antichainsIn P W).card := by
          apply Finset.card_le_card_of_injOn (fun A => A.erase x) _ hinj
          intro A hA
          obtain ⟨hAU, hAx⟩ := Finset.mem_filter.1 hA
          obtain ⟨hsub, ha⟩ := (mem_antichainsIn P).1 hAU
          refine (mem_antichainsIn P).2 ⟨?_, antichain_mono (Finset.erase_subset x A) ha⟩
          intro a ham
          obtain ⟨hax, haA⟩ := Finset.mem_erase.1 ham
          exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hax, hsub haA⟩, ha x hAx a haA, ha a haA x hAx⟩
        have hwW (A : Finset (Fin n)) (hA : A ∈ antichainsIn P W) : A.card ≤ k := by
          obtain ⟨hsub, ha⟩ := (mem_antichainsIn P).1 hA
          have hsubV : W ⊆ V := Finset.filter_subset _ _
          have hxA : x ∉ A := fun h => hxV (hsubV (hsub h))
          have hmax' : (insert x A).card ≤ k + 1 := by
            apply hw
            refine (mem_antichainsIn P).2 ⟨Finset.insert_subset hx (hsub.trans
              (hsubV.trans (Finset.erase_subset x U))), ?_⟩
            intro a ha' b hb'
            rcases Finset.mem_insert.1 ha' with rfl | haA
            · rcases Finset.mem_insert.1 hb' with rfl | hbA
              · exact @lt_irrefl _ P.toPreorder _
              · exact (Finset.mem_filter.1 (hsub hbA)).2.1
            · rcases Finset.mem_insert.1 hb' with rfl | hbA
              · exact (Finset.mem_filter.1 (hsub haA)).2.2
              · exact ha _ haA _ hbA
          rw [Finset.card_insert_of_notMem hxA] at hmax'
          omega
        have hv := ih V hV (k+1) (fun A hA => hw A (hrestrict A hA))
        have hz := ih W hW k hwW
        have hb : ((inside.card : ℝ) + (outside.card : ℝ)) ≤
            (3 / 2 : ℝ) ^ (V.erase y).card * (4 / 3 : ℝ) ^ k +
              (3 / 2 : ℝ) ^ V.card * (4 / 3 : ℝ) ^ (k+1) := by
          have hwiden : (3 / 2 : ℝ) ^ W.card ≤ (3 / 2 : ℝ) ^ (V.erase y).card :=
            pow_le_pow_right₀ (by norm_num) hcardW
          exact add_le_add ((Nat.cast_le.2 hin).trans (hz.trans
            (mul_le_mul_of_nonneg_right hwiden (by positivity)))) ((Nat.cast_le.2 hout).trans hv)
        rw [← Nat.cast_add, hpartition] at hb
        convert hb using 1
        rw [← hcardV, ← Finset.card_erase_add_one hy]
        simp only [pow_succ]
        ring
      · push Not at hnear
        have hwV (A : Finset (Fin n)) (hA : A ∈ antichainsIn P V) : A.card ≤ k := by
          obtain ⟨hsub, ha⟩ := (mem_antichainsIn P).1 hA
          have hxA : x ∉ A := fun h => hxV (hsub h)
          have hmax : (insert x A).card ≤ k + 1 := by
            apply hw
            refine (mem_antichainsIn P).2 ⟨Finset.insert_subset hx (hsub.trans (Finset.erase_subset x U)), ?_⟩
            intro a ha' b hb'
            rcases Finset.mem_insert.1 ha' with rfl | haA
            · rcases Finset.mem_insert.1 hb' with rfl | hbA
              · exact @lt_irrefl _ P.toPreorder _
              · exact (hnear b (hsub hbA)).1
            · rcases Finset.mem_insert.1 hb' with rfl | hbA
              · exact (hnear a (hsub haA)).2
              · exact ha _ haA _ hbA
          rw [Finset.card_insert_of_notMem hxA] at hmax
          omega
        have hin : inside.card ≤ (antichainsIn P V).card := by
          apply Finset.card_le_card_of_injOn (fun A => A.erase x) _ hinj
          intro A hA
          obtain ⟨hsub, ha⟩ := (mem_antichainsIn P).1 (Finset.mem_filter.1 hA).1
          exact (mem_antichainsIn P).2 ⟨Finset.erase_subset_erase _ hsub,
            antichain_mono (Finset.erase_subset x A) ha⟩
        have hv := ih V hV k hwV
        have hb : ((inside.card : ℝ) + (outside.card : ℝ)) ≤
            (3 / 2 : ℝ) ^ V.card * (4 / 3 : ℝ) ^ k +
              (3 / 2 : ℝ) ^ V.card * (4 / 3 : ℝ) ^ k :=
          add_le_add ((Nat.cast_le.2 hin).trans hv) ((Nat.cast_le.2 hout).trans hv)
        rw [← Nat.cast_add, hpartition] at hb
        convert hb using 1
        rw [← hcardV]
        simp only [pow_succ]
        ring
    · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.1 hU
      subst U
      have ha : Antichain P (∅ : Finset (Fin n)) := by
        intro a ha
        simp at ha
      have hc : antichainsIn P ∅ = {∅} := by
        ext A
        rw [mem_antichainsIn, Finset.mem_singleton, Finset.subset_empty]
        exact ⟨And.left, fun h => ⟨h, h.symm ▸ ha⟩⟩
      simpa [hc] using
        (one_le_pow₀ (show (1 : ℝ) ≤ 4 / 3 by norm_num) (n := w))

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) :
    (idealCount P Finset.univ : ℝ) ≤ 2 ^ n * (3 / 4 : ℝ) ^ (n - width P) := by
  classical
  have hc := (CountingLinExt33.ideals_antichains n P).1.ncard_eq
  have hideals : (↑((Finset.univ : Finset (Fin n)).powerset.filter (IdealOn P Finset.univ)) :
      Set (Finset (Fin n))) = {I | IdealOn P Finset.univ I} := by ext I; simp
  have hac : (↑(antichainsIn P Finset.univ) : Set (Finset (Fin n))) =
      {A | Antichain P A} := by ext A; simp [mem_antichainsIn]
  rw [← hideals, ← hac, Set.ncard_coe_finset, Set.ncard_coe_finset] at hc
  change idealCount P Finset.univ = _ at hc
  rw [hc]
  have hw : width P ≤ n := by
    unfold width
    apply Finset.sup_le
    intro A _
    simpa using Finset.card_le_univ A
  have hbound := count_antichains P Finset.univ (width P) (fun A hA => by
    unfold width
    exact Finset.le_sup (f := Finset.card) hA)
  simp only [Finset.card_univ, Fintype.card_fin] at hbound
  convert hbound using 1
  let w := width P
  change (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ (n - w) = (3 / 2 : ℝ) ^ n * (4 / 3 : ℝ) ^ w
  have hpow (r : ℝ) : r ^ n = r ^ (n - w) * r ^ w := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  have h1 : (2 : ℝ) * (3 / 4) = 3 / 2 := by norm_num
  have h2 : (3 / 2 : ℝ) * (4 / 3) = 2 := by norm_num
  calc
    (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ (n - w) =
        ((2 : ℝ) * (3 / 4)) ^ (n - w) * 2 ^ w := by rw [hpow 2, mul_pow]; ring
    _ = (3 / 2 : ℝ) ^ (n - w) * ((3 / 2 : ℝ) * (4 / 3)) ^ w := by rw [h1, h2]
    _ = (3 / 2 : ℝ) ^ n * (4 / 3 : ℝ) ^ w := by rw [hpow (3 / 2), mul_pow]; ring
