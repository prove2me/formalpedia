-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousInverseRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:24:00.80817+00:00
-- url     : https://prove2.me/submissions/dee3d817-2d3a-4bdd-a93c-f608d024dfeb

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω)
    (hmono : Monotone (fun t => L t w))
    (hcont : Continuous (fun t => L t w))
    (hzero : L 0 w = 0)
    (s u : NNReal) (hu : inverseLocalTime L s w = (u : WithTop NNReal)) :
    L u w = s ∧
      ∀ r v : NNReal, inverseLocalTime L (s + r) w = (v : WithTop NNReal) →
        u ≤ v ∧ inverseLocalTime (fun t z => L (u + t) z - s) r w =
          (v - u : NNReal) := by
  have hcut (a b : NNReal) (hb : inverseLocalTime L a w = (b : WithTop NNReal)) :
      (∀ t < b, L t w ≤ a) ∧ (∀ t > b, a < L t w) := by
    constructor
    · intro t ht
      by_contra! hn
      have h := sInf_le (show (t : WithTop NNReal) ∈
        (fun t : NNReal => (t : WithTop NNReal)) '' {t | a < L t w} from ⟨t,hn,rfl⟩)
      change inverseLocalTime L a w ≤ (t : WithTop NNReal) at h
      rw [hb] at h
      exact (not_le_of_gt ht) (WithTop.coe_le_coe.mp h)
    · intro t ht
      by_contra! hn
      have h : (t : WithTop NNReal) ≤ inverseLocalTime L a w := by
        apply le_sInf
        rintro _ ⟨x,hx,rfl⟩
        exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hxt =>
          (not_lt_of_ge (le_trans (hmono hxt.le) hn)) hx))
      rw [hb] at h
      exact (not_le_of_gt ht) (WithTop.coe_le_coe.mp h)
  obtain ⟨hbelow,habove⟩ := hcut s u hu
  have hlu : L u w = s := by
    apply le_antisymm
    · by_cases h : u = 0
      · simp [h,hzero]
      · have hc : IsClosed {t : NNReal | L t w ≤ s} := isClosed_le hcont continuous_const
        have hh : closure (Iio u) ⊆ {t : NNReal | L t w ≤ s} :=
          closure_minimal (fun t ht => hbelow t ht) hc
        apply hh
        rw [closure_Iio' (show (Iio u).Nonempty from ⟨0,show (0 : NNReal) < u from bot_lt_iff_ne_bot.mpr h⟩)]
        exact show u ≤ u from le_rfl
    · have hc : IsClosed {t : NNReal | s ≤ L t w} := isClosed_le continuous_const hcont
      have hh : closure (Ioi u) ⊆ {t : NNReal | s ≤ L t w} :=
        closure_minimal (fun t ht => (habove t ht).le) hc
      apply hh
      rw [closure_Ioi]
      exact show u ≤ u from le_rfl
  refine ⟨hlu,?_⟩
  intro r v hv
  obtain ⟨hb,ha⟩ := hcut (s+r) v hv
  have huv : u ≤ v := by
    by_contra! h
    obtain ⟨t,htv,htu⟩ := exists_between h
    exact (not_lt_of_ge (hbelow t htu)) ((le_self_add : s ≤ s+r).trans_lt (ha t htv))
  refine ⟨huv,?_⟩
  apply le_antisymm
  · by_contra! h
    cases he : inverseLocalTime (fun t z => L (u+t) z-s) r w using WithTop.recTopCoe with
    | top =>
      have hx : r < L (u+(v-u+1)) w-s := by
        have hlt : v < u+(v-u+1) := by rw [← add_assoc, add_tsub_cancel_of_le huv]; exact lt_add_of_pos_right _ zero_lt_one
        exact lt_tsub_iff_right.mpr (by simpa [add_comm] using ha _ hlt)
      have hh := sInf_le (show ((v-u+1 : NNReal) : WithTop NNReal) ∈
        (fun t : NNReal => (t : WithTop NNReal)) '' {t | r < L (u+t) w-s} from ⟨_,hx,rfl⟩)
      change inverseLocalTime (fun t z => L (u+t) z-s) r w ≤ _ at hh
      rw [he] at hh
      exact WithTop.coe_ne_top (top_unique hh)
    | coe x =>
      have hx : v-u < x := by rw [he] at h; exact WithTop.coe_lt_coe.mp h
      obtain ⟨t,ht,htx⟩ := exists_between hx
      have hlt : v < u+t := by
        calc v = u+(v-u) := (add_tsub_cancel_of_le huv).symm
             _ < u+t := add_lt_add_right ht u
      have hmem : r < L (u+t) w-s := lt_tsub_iff_right.mpr (by simpa [add_comm] using ha _ hlt)
      have hh := sInf_le (show (t : WithTop NNReal) ∈
        (fun t : NNReal => (t : WithTop NNReal)) '' {t | r < L (u+t) w-s} from ⟨t,hmem,rfl⟩)
      change inverseLocalTime (fun t z => L (u+t) z-s) r w ≤ _ at hh
      rw [he] at hh
      exact (not_le_of_gt htx) (WithTop.coe_le_coe.mp hh)
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! h
    have hlt : u+t < v := by
      calc u+t < u+(v-u) := add_lt_add_right h u
           _ = v := add_tsub_cancel_of_le huv
    change r < L (u+t) w-s at ht
    have hsum : r+s < L (u+t) w := lt_tsub_iff_right.mp ht
    exact (not_lt_of_ge (hb _ hlt)) (by simpa [add_comm] using hsum)
