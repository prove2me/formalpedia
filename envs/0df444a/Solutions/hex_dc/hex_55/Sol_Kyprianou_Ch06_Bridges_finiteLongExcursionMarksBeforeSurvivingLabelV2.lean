-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteLongExcursionMarksBeforeSurvivingLabelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:21:47.586283+00:00
-- url     : https://prove2.me/submissions/20832542-66d0-4880-9243-d638e6727d43

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (H δ : NNReal)
    (hH : (H : WithTop NNReal) < totalLocalTimeV2 L w)
    (hδ : 0 < δ) :
    ({a : NNReal × ExcursionMarkV2 | 0 < a.1 ∧ a.1 ≤ H ∧
      indexedExcursionV2 X L a.1 w = some a.2 ∧
      (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}).Finite := by
  classical
  let S : Set (NNReal × ExcursionMarkV2) := {a | 0 < a.1 ∧ a.1 ≤ H ∧
    indexedExcursionV2 X L a.1 w = some a.2 ∧
    (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}
  let l (s : NNReal) := excursionInverseClockLeftV2 L s w
  let r (s : NNReal) := excursionInverseClockV2 L s w
  have hex : ∃ T : NNReal, H < L T w := by
    by_contra hn
    apply not_le_of_gt hH
    apply iSup_le
    intro t
    exact WithTop.coe_le_coe.mpr (le_of_not_gt fun ht => hn ⟨t,ht⟩)
  obtain ⟨T,hT⟩ := hex
  have hr (a : NNReal × ExcursionMarkV2) (ha : a ∈ S) : r a.1 ≤ (T : WithTop NNReal) :=
    sInf_le ⟨T,ha.2.1.trans_lt hT,rfl⟩
  have hdata (a : NNReal × ExcursionMarkV2) (ha : a ∈ S) :
      l a.1 < r a.1 ∧ excursionLifetimeV2 a.2 =
        (( (r a.1).untopD 0 - (l a.1).untopD 0 : NNReal) : WithTop NNReal) := by
    have hz := ha.2.2.1
    have hrt : r a.1 ≠ ⊤ := ne_of_lt ((hr a ha).trans_lt (WithTop.coe_lt_top T))
    unfold indexedExcursionV2 at hz
    rcases hd : indexedExcursionDataV2 X L a.1 w with _ | data
    · simp [hd] at hz
    · simp only [hd, Option.bind_some] at hz
      split at hz
      next hv =>
        have he : data = a.2.val := congrArg Subtype.val (Option.some.inj hz)
        unfold indexedExcursionDataV2 at hd
        dsimp only at hd
        split at hd
        next hab =>
          have hdata := Option.some.inj hd
          refine ⟨hab,?_⟩
          unfold excursionLifetimeV2
          rw [← he,← hdata]
        next => contradiction
      next => contradiction
  have hl (a : NNReal × ExcursionMarkV2) (ha : a ∈ S) : l a.1 ≠ ⊤ :=
    ne_of_lt ((hdata a ha).1.trans_le le_top)
  have hrt (a : NNReal × ExcursionMarkV2) (ha : a ∈ S) : r a.1 ≠ ⊤ :=
    ne_of_lt ((hr a ha).trans_lt (WithTop.coe_lt_top T))
  let A (a : NNReal × ExcursionMarkV2) := (l a.1).untopD 0
  let B (a : NNReal × ExcursionMarkV2) := (r a.1).untopD 0
  have hAB (a : NNReal × ExcursionMarkV2) (ha : a ∈ S) : A a + δ ≤ B a := by
    have hd := ha.2.2.2
    rw [(hdata a ha).2,WithTop.coe_le_coe] at hd
    have hab : A a ≤ B a := by
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hl a ha)
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (hrt a ha)
      have ht := (hdata a ha).1.le
      rw [← hu,← hv] at ht
      simpa only [A,B,← hu,← hv,WithTop.untopD_coe,WithTop.coe_le_coe] using ht
    simpa [add_comm] using (le_tsub_iff_left hab).mp hd
  have hBT (a : NNReal × ExcursionMarkV2) (ha : a ∈ S) : B a ≤ T := by
    have hh := hr a ha
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hrt a ha)
    rw [← hu,WithTop.coe_le_coe] at hh
    simpa only [B,← hu,WithTop.untopD_coe] using hh
  have hsep (a b : NNReal × ExcursionMarkV2) (ha : a ∈ S) (hb : b ∈ S)
      (hab : a.1 < b.1) : B a ≤ A b := by
    have hh : r a.1 ≤ l b.1 := by
      change excursionInverseClockV2 L a.1 w ≤ excursionInverseClockLeftV2 L b.1 w
      rw [excursionInverseClockLeftV2,if_neg (ne_of_gt hb.1)]
      exact le_sSup ⟨a.1,hab,rfl⟩
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hrt a ha)
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (hl b hb)
    rw [← hu,← hv,WithTop.coe_le_coe] at hh
    simpa only [A,B,← hu,← hv,WithTop.untopD_coe] using hh
  let f (a : NNReal × ExcursionMarkV2) : Nat := ⌊(A a / δ)⌋₊
  apply Set.Finite.of_injOn (t := Iic ⌊T / δ⌋₊) (f := f) _ _ (Set.finite_Iic _)
  · intro a ha
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      ((le_add_right le_rfl).trans ((hAB a ha).trans (hBT a ha))) zero_le)
  · intro a ha b hb he
    have hne (c d : NNReal × ExcursionMarkV2) (hc : c ∈ S) (hd : d ∈ S)
        (hcd : c.1 < d.1) : f c < f d := by
      have h := (hAB c hc).trans (hsep c d hc hd hcd)
      have hh : A c / δ + 1 ≤ A d / δ := by
        rw [← div_self hδ.ne',← add_div]
        exact div_le_div_of_nonneg_right h zero_le
      have hfl := Nat.floor_le (zero_le : 0 ≤ A c / δ)
      have hfu := Nat.lt_floor_add_one (A d / δ)
      by_contra! hn
      have hcast : (f d : NNReal) ≤ (f c : NNReal) := by exact_mod_cast hn
      change (f c : NNReal) ≤ A c / δ at hfl
      change A d / δ < (f d : NNReal) + 1 at hfu
      have h1 : (f d : NNReal) + 1 ≤ A d / δ := by
        calc
          _ ≤ (f c : NNReal) + 1 := add_le_add_left hcast _
          _ ≤ A c / δ + 1 := add_le_add_left hfl _
          _ ≤ _ := hh
      exact (not_lt_of_ge h1) hfu
    have hab : a.1 = b.1 := by
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · exact False.elim ((hne a b ha hb h).ne he)
      · exact h
      · exact False.elim ((hne b a hb ha h).ne he.symm)
    apply Prod.ext hab
    exact Option.some.inj (ha.2.2.1.symm.trans (hab ▸ hb.2.2.1))
