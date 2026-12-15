-- Prove2me | solution 1 for QAlgorithms.GottesmanIntro.gv1592_isotropic_witness_v2
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T01:02:25.114686+00:00
-- url     : https://prove2.me/submissions/00da2829-1873-4cd7-9b32-9ff7a61ae7df

import Definitions.hex_93.hex_08.Def_QAlgorithms_Defs_FTCircuit
set_option autoImplicit false
open QAlgorithms QAlgorithms.Stabilizer
open scoped Matrix
open scoped BigOperators
open QAlgorithms

namespace GVAux
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem card_filter_mem (S : Submodule (ZMod 2) V) [DecidablePred (· ∈ S)] :
    (Finset.univ.filter (fun v : V => v ∈ S)).card = 2 ^ Module.finrank (ZMod 2) S := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2)]
  simp [Nat.card_zmod]

theorem orth_card (B : LinearMap.BilinForm (ZMod 2) V) (hnd : B.Nondegenerate)
    (S : Submodule (ZMod 2) V) [DecidablePred (· ∈ B.orthogonal S)] :
    (Finset.univ.filter (fun v : V => v ∈ B.orthogonal S)).card = 2 ^ (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) S) := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  rw [card_filter_mem, LinearMap.BilinForm.finrank_orthogonal hnd]

theorem orth_witness (B : LinearMap.BilinForm (ZMod 2) V) (hnd : B.Nondegenerate)
    (hsymm : ∀ u v, B u v = B v u)
    (S : Submodule (ZMod 2) V) (w : V) (hw : w ∉ S) :
    ∃ v ∈ B.orthogonal S, B v w ≠ 0 := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have hrefl : B.IsRefl := fun x y h => by rw [hsymm]; exact h
  by_contra hcon
  push Not at hcon
  apply hw
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl S, LinearMap.BilinForm.mem_orthogonal_iff]
  intro v hv
  exact hcon v hv

theorem half_count [DecidableEq V] (P : Finset V) (f : V → ZMod 2)
    (hadd : ∀ v v0, f (v + v0) = f v + f v0)
    (hP : ∀ v ∈ P, ∀ v0 ∈ P, v + v0 ∈ P) (v0 : V) (hv0 : v0 ∈ P) (hf : f v0 ≠ 0) :
    2 * (P.filter (fun v => f v = 0)).card = P.card := by
  have h1 : (P.filter (fun v => f v = 0)).card = (P.filter (fun v => ¬ f v = 0)).card := by
    apply Finset.card_nbij' (fun v => v + v0) (fun v => v + v0)
    · intro v hv
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hv ⊢
      refine ⟨hP _ hv.1 _ hv0, ?_⟩
      rw [hadd, hv.2, zero_add]; exact hf
    · intro v hv
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hv ⊢
      refine ⟨hP _ hv.1 _ hv0, ?_⟩
      have := hadd v v0
      have h2 : f v ≠ 0 := hv.2
      have h3 : f v0 = 1 := by
        revert hf; generalize f v0 = a; revert a; decide
      have h4 : f v = 1 := by
        revert h2; generalize f v = a; revert a; decide
      rw [this, h3, h4]; decide
    · intro v hv
      have : v + v0 + v0 = v := by
        have h2 : v0 + v0 = 0 := by
          have : (2 : ZMod 2) • v0 = 0 := by
            rw [show (2 : ZMod 2) = 0 from by decide, zero_smul]
          rwa [two_smul] at this
        rw [add_assoc, h2, add_zero]
      exact this
    · intro v hv
      have : v + v0 + v0 = v := by
        have h2 : v0 + v0 = 0 := by
          have : (2 : ZMod 2) • v0 = 0 := by
            rw [show (2 : ZMod 2) = 0 from by decide, zero_smul]
          rwa [two_smul] at this
        rw [add_assoc, h2, add_zero]
      exact this
  have h2 := Finset.card_filter_add_card_filter_not (s := P) (fun v => f v = 0)
  omega

theorem arith_gv (s T w p e G Sg : ℕ) (hs : 1 ≤ s) (hT : 1 ≤ T) (hw : w + 1 ≤ 2 * T) (he : 1 ≤ e)
    (hp : p = s * (2 * T) * (2 * T) * e) (hG : p ≤ G + w * s + s)
    (hTG : T * G ≤ Sg) (hSg : 2 * Sg + 2 * w * s = w * p) : False := by
  have hp' : (p : ℤ) = s * (2 * T) * (2 * T) * e := by exact_mod_cast hp
  have hG' : (p : ℤ) ≤ G + w * s + s := by exact_mod_cast hG
  have hTG' : (T : ℤ) * G ≤ Sg := by exact_mod_cast hTG
  have hSg' : 2 * (Sg : ℤ) + 2 * w * s = w * p := by exact_mod_cast hSg
  have hw' : (w : ℤ) + 1 ≤ 2 * T := by exact_mod_cast hw
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hT' : (1 : ℤ) ≤ T := by exact_mod_cast hT
  have he' : (1 : ℤ) ≤ e := by exact_mod_cast he
  have hw0 : (0 : ℤ) ≤ w := by positivity
  have hpge : (s : ℤ) * (2 * T) * (2 * T) ≤ p := by
    rw [hp']
    have : (0 : ℤ) ≤ s * (2 * T) * (2 * T) := by positivity
    nlinarith
  have h1 : (2 * T : ℤ) * (p - s - w * s) ≤ 2 * Sg := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hw') (show (0:ℤ) ≤ 2*T*s - 2*s + p by nlinarith [mul_nonneg (sub_nonneg.2 hT') (sub_nonneg.2 hs')]), mul_nonneg (sub_nonneg.2 hT') (sub_nonneg.2 hs')]

open scoped Classical in
theorem step_gv (B : LinearMap.BilinForm (ZMod 2) V) (hnd : B.Nondegenerate)
    (hsymm : ∀ u v, B u v = B v u)
    (n m i : ℕ) (hdim : Module.finrank (ZMod 2) V = 2 * n) (hmn : m ≤ n) (him : i < m)
    (S : Submodule (ZMod 2) V) (hS : ∀ u ∈ S, ∀ v ∈ S, B u v = 0)
    (hi : Module.finrank (ZMod 2) S = i)
    (W : Finset V) (hWS : ∀ w ∈ W, w ∉ S)
    (hcard : (W.filter (fun w => w ∈ B.orthogonal S)).card + 1 ≤ 2 ^ (m - i)) :
    ∃ v ∈ B.orthogonal S, v ∉ S ∧ (∀ s ∈ S, v + s ∉ W) ∧
      (W.filter (fun w => w ∈ B.orthogonal S ∧ B v w = 0)).card + 1 ≤ 2 ^ (m - i - 1) := by
  classical
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  set O := B.orthogonal S with hO
  set P : Finset V := Finset.univ.filter (· ∈ O) with hPdef
  set Sf : Finset V := Finset.univ.filter (· ∈ S) with hSfdef
  set Wp : Finset V := W.filter (· ∈ O) with hWp
  have hSO : ∀ x ∈ S, x ∈ O := fun x hx => by
    rw [hO, LinearMap.BilinForm.mem_orthogonal_iff]; intro y hy; exact hS y hy x hx
  have hSfP : Sf ⊆ P := by
    intro x hx
    simp only [hPdef, hSfdef, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hSO x hx
  have hPcard : P.card = 2 ^ (2 * n - i) := by rw [hPdef, hO, orth_card B hnd S, hdim, hi]
  have hSfcard : Sf.card = 2 ^ i := by rw [hSfdef, card_filter_mem, hi]
  set C := P \ Sf with hCdef
  have hCcard : C.card + Sf.card = P.card := Finset.card_sdiff_add_card_eq_card hSfP
  have hw_count : ∀ w ∈ Wp, 2 * (C.filter (fun v => B v w = 0)).card + 2 * Sf.card = P.card := by
    intro w hw
    have hwW : w ∈ W := (Finset.mem_filter.1 hw).1
    have hwO : w ∈ O := (Finset.mem_filter.1 hw).2
    obtain ⟨v0, hv0, hv0n⟩ := orth_witness B hnd hsymm S w (hWS w hwW)
    have h := half_count P (fun v => B v w) (fun v v0 => by simp)
      (by
        intro a ha b hb
        simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        exact O.add_mem ha hb) v0
      (by simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv0) hv0n
    have hsplit : (P.filter (fun v => B v w = 0)).card = (C.filter (fun v => B v w = 0)).card + Sf.card := by
      have : P.filter (fun v => B v w = 0) = C.filter (fun v => B v w = 0) ∪ Sf := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, hCdef]
        constructor
        · rintro ⟨hxP, hx0⟩
          by_cases hxS : x ∈ Sf
          · right; exact hxS
          · left; exact ⟨⟨hxP, hxS⟩, hx0⟩
        · rintro (⟨⟨hxP, _⟩, hx0⟩ | hxS)
          · exact ⟨hxP, hx0⟩
          · refine ⟨hSfP hxS, ?_⟩
            have : x ∈ S := by simpa [hSfdef] using hxS
            exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hwO) x this
      rw [this, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_filter, Finset.mem_sdiff, hCdef] at hx
      exact hx.1.2 hx'
    omega
  have hbip := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := C) (t := Wp) (fun v w => B v w = 0)
  have hsum : 2 * (∑ v ∈ C, (Wp.filter (fun w => B v w = 0)).card) + 2 * Sf.card * Wp.card
      = Wp.card * P.card := by
    have h1 : ∑ w ∈ Wp, (2 * (C.filter (fun v => B v w = 0)).card + 2 * Sf.card) = ∑ w ∈ Wp, P.card :=
      Finset.sum_congr rfl hw_count
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const] at h1
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hbip
    rw [hbip]
    simp only [smul_eq_mul] at h1
    nlinarith [h1]
  -- bad and good
  set Bad := C.filter (fun v => ∃ s ∈ S, v + s ∈ W) with hBad
  set Good := C.filter (fun v => ¬ ∃ s ∈ S, v + s ∈ W) with hGood
  have hBadcard : Bad.card ≤ Wp.card * Sf.card := by
    have hsub : Bad ⊆ (Wp ×ˢ Sf).image (fun x => x.1 - x.2) := by
      intro v hv
      simp only [hBad, Finset.mem_filter] at hv
      obtain ⟨hvC, s, hs, hvs⟩ := hv
      have hvO : v ∈ O := by
        have := (Finset.mem_sdiff.1 hvC).1
        simpa [hPdef] using this
      rw [Finset.mem_image]
      refine ⟨(v + s, s), ?_, by simp⟩
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · simp only [hWp, Finset.mem_filter]
        exact ⟨hvs, O.add_mem hvO (hSO s hs)⟩
      · simpa [hSfdef] using hs
    calc Bad.card ≤ ((Wp ×ˢ Sf).image (fun x => x.1 - x.2)).card := Finset.card_le_card hsub
      _ ≤ (Wp ×ˢ Sf).card := Finset.card_image_le
      _ = Wp.card * Sf.card := Finset.card_product _ _
  have hBG := Finset.card_filter_add_card_filter_not (s := C) (fun v => ∃ s ∈ S, v + s ∈ W)
  have hr : 2 * 2 ^ (m - i - 1) = 2 ^ (m - i) := by
    rw [← pow_succ']; congr 1; omega
  have hex : ∃ v ∈ Good, (Wp.filter (fun w => B v w = 0)).card + 1 ≤ 2 ^ (m - i - 1) := by
    by_contra hcon
    push Not at hcon
    have hge : ∀ v ∈ Good, 2 ^ (m - i - 1) ≤ (Wp.filter (fun w => B v w = 0)).card := by
      intro v hv; have := hcon v hv; omega
    have h1 := Finset.card_nsmul_le_sum Good (fun v => (Wp.filter (fun w => B v w = 0)).card)
      (2 ^ (m - i - 1)) hge
    have h2 : ∑ v ∈ Good, (Wp.filter (fun w => B v w = 0)).card
        ≤ ∑ v ∈ C, (Wp.filter (fun w => B v w = 0)).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hpe : P.card = Sf.card * (2 * 2 ^ (m - i - 1)) * (2 * 2 ^ (m - i - 1)) * 2 ^ (2 * n - 2 * m) := by
      rw [hr, hPcard, hSfcard, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    refine arith_gv Sf.card (2 ^ (m - i - 1)) Wp.card P.card (2 ^ (2 * n - 2 * m)) Good.card
      (∑ v ∈ C, (Wp.filter (fun w => B v w = 0)).card) ?_ ?_ ?_ ?_ hpe ?_ ?_ ?_
    · rw [hSfcard]; exact Nat.one_le_two_pow
    · exact Nat.one_le_two_pow
    · rw [hr]; exact hcard
    · exact Nat.one_le_two_pow
    · simp only [smul_eq_mul] at h1
      have : Bad.card + Good.card = C.card := hBG
      nlinarith [hBadcard]
    · simp only [smul_eq_mul] at h1
      nlinarith [h1, h2]
    · nlinarith [hsum]
  obtain ⟨v, hvG, hvs⟩ := hex
  simp only [hGood, Finset.mem_filter, hCdef, Finset.mem_sdiff] at hvG
  obtain ⟨⟨hvP, hvS⟩, hvgood⟩ := hvG
  refine ⟨v, by simpa [hPdef] using hvP, fun h => hvS (by simpa [hSfdef] using h), ?_, ?_⟩
  · intro s hs hW; exact hvgood ⟨s, hs, hW⟩
  · have : W.filter (fun w => w ∈ O ∧ B v w = 0) = Wp.filter (fun w => B v w = 0) := by
      ext x; simp [hWp, and_assoc]
    rw [this]; exact hvs


open scoped Classical in
theorem exists_iso (B : LinearMap.BilinForm (ZMod 2) V) (hnd : B.Nondegenerate)
    (hsymm : ∀ u v, B u v = B v u) (halt : ∀ v, B v v = 0)
    (n m : ℕ) (hdim : Module.finrank (ZMod 2) V = 2 * n) (hmn : m ≤ n)
    (W : Finset V) (h0 : (0 : V) ∉ W) (hW : W.card + 1 ≤ 2 ^ m) :
    ∃ S : Submodule (ZMod 2) V, (∀ u ∈ S, ∀ v ∈ S, B u v = 0) ∧
      Module.finrank (ZMod 2) S = m ∧ ∀ w ∈ W, w ∈ B.orthogonal S → False := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have key : ∀ i, i ≤ m → ∃ S : Submodule (ZMod 2) V, (∀ u ∈ S, ∀ v ∈ S, B u v = 0) ∧
      Module.finrank (ZMod 2) S = i ∧ (∀ w ∈ W, w ∉ S) ∧
      (W.filter (fun w => w ∈ B.orthogonal S)).card + 1 ≤ 2 ^ (m - i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨⊥, ?_, by simp, ?_, ?_⟩
      · intro u hu v hv
        rw [Submodule.mem_bot] at hu; subst hu; simp
      · intro w hw hwb
        rw [Submodule.mem_bot] at hwb; subst hwb; exact h0 hw
      · have : W.filter (fun w => w ∈ B.orthogonal ⊥) = W := by
          apply Finset.filter_true_of_mem
          intro w _; simp
        rw [this]; simpa using hW
    | succ i ih =>
      intro hi
      obtain ⟨S, hS, hSi, hWS, hcard⟩ := ih (by omega)
      obtain ⟨v, hvO, hvS, hgood, hsurv⟩ := step_gv B hnd hsymm n m i hdim hmn (by omega) S hS hSi W hWS hcard
      have hvO' : ∀ s ∈ S, B s v = 0 := LinearMap.BilinForm.mem_orthogonal_iff.1 hvO
      have hv0 : v ≠ 0 := fun h => hvS (h ▸ S.zero_mem)
      refine ⟨S ⊔ Submodule.span (ZMod 2) {v}, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
        obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hb'
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hS a ha a' ha', hvO' a ha, hsymm v a', hvO' a' ha', halt v]
        simp
      · have h1 := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span (ZMod 2) {v})
        have hdisj : S ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
          rw [← disjoint_iff]
          exact (Submodule.disjoint_span_singleton' hv0).2 hvS |>.symm.symm
        rw [hdisj, finrank_bot, finrank_span_singleton hv0] at h1
        omega
      · intro w hw hwS
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hwS
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
        have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hc c with rfl | rfl
        · simp at hw; exact hWS _ hw ha
        · simp only [one_smul] at hw
          rw [add_comm] at hw
          exact hgood a ha hw
      · have : W.filter (fun w => w ∈ B.orthogonal (S ⊔ Submodule.span (ZMod 2) {v}))
            = W.filter (fun w => w ∈ B.orthogonal S ∧ B v w = 0) := by
          apply Finset.filter_congr
          intro w _
          rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.mem_orthogonal_iff]
          constructor
          · intro h
            exact ⟨fun s hs => h s (Submodule.mem_sup_left hs),
              h v (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))⟩
          · rintro ⟨h1, h2⟩ x hx
            obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
            simp [h1 a ha, h2]
        rw [this]
        have : m - (i + 1) = m - i - 1 := by omega
        rw [this]; exact hsurv
  obtain ⟨S, hS, hSm, hWS, hcard⟩ := key m le_rfl
  refine ⟨S, hS, hSm, ?_⟩
  intro w hw hwO
  have : w ∈ W.filter (fun w => w ∈ B.orthogonal S) := Finset.mem_filter.2 ⟨hw, hwO⟩
  have h1 := Finset.card_pos.2 ⟨w, this⟩
  rw [Nat.sub_self, pow_zero] at hcard
  omega

theorem fiber_card (n : ℕ) (T : Finset (Fin n)) :
    (Finset.univ.filter (fun f : Fin n → ZMod 2 × ZMod 2 =>
      Finset.univ.filter (fun q => f q ≠ 0) = T)).card = 3 ^ T.card := by
  classical
  have h3 : (Finset.univ.filter (fun a : ZMod 2 × ZMod 2 => a ≠ 0)).card = 3 := by decide
  have : Finset.univ.filter (fun f : Fin n → ZMod 2 × ZMod 2 =>
      Finset.univ.filter (fun q => f q ≠ 0) = T) =
      Fintype.piFinset (fun q => if q ∈ T then Finset.univ.filter (fun a : ZMod 2 × ZMod 2 => a ≠ 0) else {0}) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h q
      by_cases hq : q ∈ T
      · rw [if_pos hq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← h] at hq
        simpa using hq
      · rw [if_neg hq]
        rw [← h] at hq
        simpa using hq
    · intro h
      ext q
      have := h q
      by_cases hq : q ∈ T
      · rw [if_pos hq] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
        simp [hq, this]
      · rw [if_neg hq] at this
        simp only [Finset.mem_singleton] at this
        simp [hq, this]
  rw [this, Fintype.card_piFinset]
  have h4 : ∀ q : Fin n, (if q ∈ T then Finset.univ.filter (fun a : ZMod 2 × ZMod 2 => a ≠ 0) else {0}).card
      = if q ∈ T then 3 else 1 := by
    intro q; split_ifs <;> simp [h3]
  rw [Finset.prod_congr rfl (fun q _ => h4 q), Finset.prod_ite]
  simp

theorem fiber_weight (n j : ℕ) :
    (Finset.univ.filter (fun f : Fin n → ZMod 2 × ZMod 2 =>
      (Finset.univ.filter (fun q => f q ≠ 0)).card = j)).card = 3 ^ j * n.choose j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin n → ZMod 2 × ZMod 2 =>
      Finset.univ.filter (fun q => f q ≠ 0)) (t := Finset.powersetCard j Finset.univ)]
  · have : ∀ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter (fun f : Fin n → ZMod 2 × ZMod 2 =>
          (Finset.univ.filter (fun q => f q ≠ 0)).card = j)).filter
          (fun f => Finset.univ.filter (fun q => f q ≠ 0) = T)).card = 3 ^ j := by
      intro T hT
      rw [Finset.mem_powersetCard] at hT
      have : (Finset.univ.filter (fun f : Fin n → ZMod 2 × ZMod 2 =>
          (Finset.univ.filter (fun q => f q ≠ 0)).card = j)).filter
          (fun f => Finset.univ.filter (fun q => f q ≠ 0) = T) =
          Finset.univ.filter (fun f : Fin n → ZMod 2 × ZMod 2 =>
            Finset.univ.filter (fun q => f q ≠ 0) = T) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [h]; exact hT.2, h⟩
      rw [this, fiber_card, hT.2]
    rw [Finset.sum_congr rfl this]
    simp [Finset.card_powersetCard, mul_comm]
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact hf

theorem count_low (n d : ℕ) :
    (Finset.univ.filter (fun f : Fin n → ZMod 2 × ZMod 2 =>
      (Finset.univ.filter (fun q => f q ≠ 0)).card < d)).card
      = ∑ j ∈ Finset.range d, 3 ^ j * n.choose j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin n → ZMod 2 × ZMod 2 =>
      (Finset.univ.filter (fun q => f q ≠ 0)).card) (t := Finset.range d)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [← fiber_weight n j]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      rw [Finset.mem_range] at hj; omega
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hf
    simpa using hf


abbrev Vn (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

noncomputable def spB (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Vn n) :=
  LinearMap.mk₂ (ZMod 2)
    (fun u v => Finset.sum Finset.univ (fun q : Fin n => u.1 q * v.2 q + u.2 q * v.1 q))
    (by intros; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro q _; simp; ring)
    (by intros; rw [smul_eq_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; simp; ring)
    (by intros; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro q _; simp; ring)
    (by intros; rw [smul_eq_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; simp; ring)

theorem spB_apply (n : ℕ) (u v : Vn n) :
    spB n u v = Finset.sum Finset.univ (fun q : Fin n => u.1 q * v.2 q + u.2 q * v.1 q) := rfl

theorem spB_symm (n : ℕ) (u v : Vn n) : spB n u v = spB n v u := by
  rw [spB_apply, spB_apply]
  apply Finset.sum_congr rfl; intro q _; ring

theorem spB_alt (n : ℕ) (v : Vn n) : spB n v v = 0 := by
  rw [spB_apply, ← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin n)))]
  apply Finset.sum_congr rfl; intro q _
  generalize v.1 q = a; generalize v.2 q = b
  revert a b; decide

theorem spB_nd (n : ℕ) : (spB n).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (spB n) := by
    intro u hu
    have h1 : ∀ q, u.2 q = 0 := by
      intro q
      have := hu (Pi.single q 1, 0)
      rw [spB_apply] at this
      simpa [Pi.single_apply] using this
    have h2 : ∀ q, u.1 q = 0 := by
      intro q
      have := hu (0, Pi.single q 1)
      rw [spB_apply] at this
      simpa [Pi.single_apply] using this
    exact Prod.ext (funext h2) (funext h1)
  refine ⟨hl, ?_⟩
  intro v hv
  apply hl v
  intro y
  rw [spB_symm]; exact hv y

end GVAux

theorem solution (n k d : ℕ) (hd : 1 ≤ d)
    (h : (∑ j ∈ Finset.range d, 3 ^ j * n.choose j) * 2 ^ k ≤ 2 ^ n) :
    ∃ S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      (∀ u ∈ S, ∀ v ∈ S, Finset.sum Finset.univ (fun q : Fin n => u.1 q * v.2 q + u.2 q * v.1 q) = 0) ∧
      Module.finrank (ZMod 2) S = n - k ∧
      ∀ u : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (∀ v ∈ S, Finset.sum Finset.univ (fun q : Fin n => u.1 q * v.2 q + u.2 q * v.1 q) = 0) → u ≠ 0 →
        d ≤ (Finset.univ.filter fun q => u.1 q ≠ 0 ∨ u.2 q ≠ 0).card := by
  classical
  set N := ∑ j ∈ Finset.range d, 3 ^ j * n.choose j with hN
  have hN1 : 1 ≤ N := by
    have : (1 : ℕ) ≤ ∑ j ∈ Finset.range d, 3 ^ j * n.choose j := by
      calc 1 = 3 ^ 0 * n.choose 0 := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun j => 3 ^ j * n.choose j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 hd)
    exact this
  have hkn : k ≤ n := by
    have h2 : 2 ^ k ≤ 2 ^ n := le_trans (Nat.le_mul_of_pos_left _ hN1) h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  have hNm : N ≤ 2 ^ (n - k) := by
    have h2 : N * 2 ^ k ≤ 2 ^ (n - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]; exact h
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  -- bad set
  let W : Finset (GVAux.Vn n) := Finset.univ.filter fun u =>
    u ≠ 0 ∧ (Finset.univ.filter fun q => u.1 q ≠ 0 ∨ u.2 q ≠ 0).card < d
  have hWcard : W.card + 1 ≤ 2 ^ (n - k) := by
    let e : GVAux.Vn n ≃ (Fin n → ZMod 2 × ZMod 2) := (Equiv.arrowProdEquivProdArrow _ _ _).symm
    have hcount := GVAux.count_low n d
    have h1 : (Finset.univ.filter fun u : GVAux.Vn n =>
        (Finset.univ.filter fun q => u.1 q ≠ 0 ∨ u.2 q ≠ 0).card < d).card = N := by
      rw [hN, ← hcount]
      apply Finset.card_nbij' (fun u q => (u.1 q, u.2 q)) (fun f => (fun q => (f q).1, fun q => (f q).2))
      · intro u hu
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and_or] at hu ⊢
        exact hu
      · intro f hf
        have hh : ∀ x : ZMod 2 × ZMod 2, ¬ x = 0 ↔ (¬ x.1 = 0 ∨ ¬ x.2 = 0) := by
          intro x; obtain ⟨a, b⟩ := x; revert a b; decide
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, ne_eq, hh] at hf ⊢
        exact hf
      · intro u _; rfl
      · intro f _; rfl
    have h2 : W ∪ {0} ⊆ Finset.univ.filter fun u : GVAux.Vn n =>
        (Finset.univ.filter fun q => u.1 q ≠ 0 ∨ u.2 q ≠ 0).card < d := by
      intro u hu
      simp only [Finset.mem_union, Finset.mem_singleton, W, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu ⊢
      rcases hu with hu | rfl
      · exact hu.2
      · simp; omega
    have h3 := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint (by simp [W]), Finset.card_singleton, h1] at h3
    omega
  have h0W : (0 : GVAux.Vn n) ∉ W := by simp [W]
  have hdim : Module.finrank (ZMod 2) (GVAux.Vn n) = 2 * n := by
    simp [Module.finrank_prod, Module.finrank_fin_fun]; ring
  obtain ⟨S, hS, hSm, hWS⟩ := GVAux.exists_iso (GVAux.spB n) (GVAux.spB_nd n) (GVAux.spB_symm n)
    (GVAux.spB_alt n) n (n - k) hdim (by omega) W h0W hWcard
  refine ⟨S, ?_, hSm, ?_⟩
  · intro u hu v hv
    rw [← GVAux.spB_apply]; exact hS u hu v hv
  · intro u hu hu0
    by_contra hlt
    push Not at hlt
    apply hWS u
    · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu0, hlt⟩
    · rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro s hs
      rw [GVAux.spB_symm, GVAux.spB_apply]; exact hu s hs
