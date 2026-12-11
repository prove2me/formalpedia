-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.halfUnlinkKernel_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:17:57.709332+00:00
-- url     : https://prove2.me/submissions/0006c986-e79a-4ada-a2a7-3372a6419796

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem listNext_cons (h : ℕ) (l : List ℕ) (x : ℕ) :
    listNext (h :: l) x = if h = x then l.headD 0 else listNext l x := by
  cases l with
  | nil => simp [listNext]
  | cons y rest => simp [listNext]

private lemma getLastD_cons_cons (a b : ℕ) (l : List ℕ) :
    (a :: b :: l).getLastD 0 = (b :: l).getLastD 0 := by
  simp [List.getLastD_eq_getLast?]

private lemma getLastD_mem_cons (a : ℕ) (l : List ℕ) :
    (a :: l).getLastD 0 ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [getLastD_cons_cons]
    exact List.mem_cons_of_mem a (ih b)

private theorem reverse_getLastD (l : List ℕ) : l.reverse.getLastD 0 = l.headD 0 := by
  cases l with
  | nil => rfl
  | cons y ys => simp [List.getLastD_eq_getLast?, List.getLast?_reverse]

private theorem listNext_mid (L : List ℕ) (h : ℕ) (R : List ℕ)
    (hnd : (L ++ h :: R).Nodup) : listNext (L ++ h :: R) h = R.headD 0 := by
  induction L with
  | nil =>
    simp only [List.nil_append]
    rw [listNext_cons h R h, if_pos rfl]
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hnd
    change listNext (a :: (as ++ h :: R)) h = R.headD 0
    rw [listNext_cons a (as ++ h :: R) h, if_neg hnd.1.2.1]
    exact ih hnd.2

private theorem listPrev_mid (L : List ℕ) (h : ℕ) (R : List ℕ)
    (hnd : (L ++ h :: R).Nodup) : listPrev (L ++ h :: R) h = L.getLastD 0 := by
  unfold listPrev
  rw [List.reverse_append, List.reverse_cons, List.append_assoc,
    show [h] ++ L.reverse = h :: L.reverse from rfl]
  have hrnd : (R.reverse ++ h :: L.reverse).Nodup := by
    have h1 := List.nodup_reverse.mpr hnd
    rwa [List.reverse_append, List.reverse_cons, List.append_assoc,
      show [h] ++ L.reverse = h :: L.reverse from rfl] at h1
  rw [listNext_mid R.reverse h L.reverse hrnd]
  simpa using (reverse_getLastD L.reverse)

private theorem listNext_remove (L : List ℕ) (h : ℕ) (R : List ℕ)
    (hnd : (L ++ h :: R).Nodup) {x : ℕ} (hxpos : 0 < x) (hx : x ∈ L ++ R) :
    listNext (L ++ R) x =
      if x = L.getLastD 0 then R.headD 0 else listNext (L ++ h :: R) x := by
  induction L with
  | nil =>
    simp only [List.nil_append, List.getLastD_nil, hxpos.ne', ↓reduceIte]
    rw [List.nil_append, List.nodup_cons] at hnd
    have hxh : h ≠ x := fun hc => hnd.1 (hc ▸ hx)
    rw [listNext_cons h R x, if_neg hxh]
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hnd
    have ha_ne_h : a ≠ h := hnd.1.2.1
    change listNext (a :: (as ++ R)) x =
      if x = (a :: as).getLastD 0 then R.headD 0 else listNext (a :: (as ++ h :: R)) x
    rw [listNext_cons a (as ++ R) x, listNext_cons a (as ++ h :: R) x]
    cases as with
    | nil =>
      simp only [List.nil_append, List.headD_cons]
      have hgl1 : ([a] : List ℕ).getLastD 0 = a := rfl
      rw [hgl1]
      by_cases hax : a = x
      · subst x; rw [if_pos rfl, if_pos rfl]
      · have hxR : x ∈ R := by simpa [Ne.symm hax] using hx
        have hhR : h ∉ R := (List.nodup_cons.mp (by simpa using hnd.2)).1
        have hxh : h ≠ x := fun hc => hhR (hc ▸ hxR)
        rw [if_neg hax, if_neg (Ne.symm hax), if_neg hax, listNext_cons h R x, if_neg hxh]
    | cons b bs =>
      have hgl : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 :=
        getLastD_cons_cons a b bs
      have ha_ne_last : a ≠ (b :: bs).getLastD 0 :=
        fun hc => hnd.1.1 (by simp [hc ▸ getLastD_mem_cons b bs])
      rw [hgl]
      by_cases hax : a = x
      · subst x; rw [if_pos rfl, if_neg ha_ne_last, if_pos rfl,
          List.cons_append, List.cons_append]; simp only [List.headD_cons]
      · have hx' : x ∈ (b :: bs) ++ R := by
          rw [List.cons_append, List.mem_cons] at hx
          exact hx.resolve_left (Ne.symm hax)
        have h1 := ih hnd.2 hx'
        rw [if_neg hax, h1]
        by_cases hxl : x = (b :: bs).getLastD 0
        · rw [if_pos hxl, if_pos hxl]
        · rw [if_neg hxl, if_neg hxl, if_neg hax]

private theorem listPrev_remove (L : List ℕ) (h : ℕ) (R : List ℕ)
    (hnd : (L ++ h :: R).Nodup) {x : ℕ} (hxpos : 0 < x) (hx : x ∈ L ++ R) :
    listPrev (L ++ R) x =
      if x = R.headD 0 then L.getLastD 0 else listPrev (L ++ h :: R) x := by
  unfold listPrev
  have hrnd : (R.reverse ++ h :: L.reverse).Nodup := by
    have h1 := List.nodup_reverse.mpr hnd
    rwa [List.reverse_append, List.reverse_cons, List.append_assoc,
      show [h] ++ L.reverse = h :: L.reverse from rfl] at h1
  have hrx : x ∈ R.reverse ++ L.reverse := by
    simpa [List.mem_append, List.mem_reverse, or_comm] using hx
  rw [List.reverse_append, listNext_remove R.reverse h L.reverse hrnd hxpos hrx,
    reverse_getLastD, show L.reverse.headD 0 = L.getLastD 0 from by
      simpa using (reverse_getLastD L.reverse),
    List.reverse_append, List.reverse_cons, List.append_assoc]
  rfl

theorem _root_.solution (s : ArithmeticState) (headAddr nextBase prevBase h bound : ℕ)
    (L R : List ℕ) (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h90 : s.nr 90 = headAddr) (h91 : s.nr 91 = nextBase) (h92 : s.nr 92 = prevBase)
    (h93 : s.nr 93 = h) (helb : ∀ x ∈ L ++ h :: R, x < bound)
    (hinv : HalfListInv s.nm headAddr nextBase prevBase (L ++ h :: R))
    (hdisjHeadNext : ∀ x < bound, headAddr ≠ nextBase + x)
    (hdisjHeadPrev : ∀ x < bound, headAddr ≠ prevBase + x)
    (hdisjNextPrev : ∀ x < bound, ∀ y < bound, nextBase + x ≠ prevBase + y) :
    ∃ steps ≤ 12,
      let a := (arithmeticStep halfUnlinkKernel)^[steps] s
      a.pc = 14 ∧ a.halted = false ∧ a.rm = s.rm ∧
      (∀ r < 90, a.nr r = s.nr r) ∧ (∀ r ∈ ([90, 91, 92, 93] : List ℕ), a.nr r = s.nr r) ∧
      HalfListInv a.nm headAddr nextBase prevBase (L ++ R) ∧
      a.nm (nextBase + h) = 0 ∧ a.nm (prevBase + h) = 0 ∧
      (∀ addr, addr ≠ headAddr → addr ≠ nextBase + h → addr ≠ prevBase + h →
        addr ≠ nextBase + L.getLastD 0 → addr ≠ prevBase + R.headD 0 →
        a.nm addr = s.nm addr) := by
  let p := L.getLastD 0
  let nx := R.headD 0
  have hnd : (L ++ h :: R).Nodup := hinv.nodup
  have hsubLR : (L ++ R).Sublist (L ++ h :: R) :=
    List.Sublist.append_left (List.sublist_cons_self h R) L
  have h_in : h ∈ L ++ h :: R := List.mem_append_right L List.mem_cons_self
  have hbnd : h < bound := helb h h_in
  have hp_bnd : p ≠ 0 → p < bound := by
    intro hp0
    cases L with
    | nil => exact (hp0 rfl).elim
    | cons a as => exact helb p (List.mem_append_left (h :: R) (getLastD_mem_cons a as))
  have hnx_bnd : nx ≠ 0 → nx < bound := by
    intro hnx0
    cases R with
    | nil => exact (hnx0 rfl).elim
    | cons b bs => exact helb nx (List.mem_append_right L (List.mem_cons_of_mem h (by simp [nx])))
  have hp : s.nm (prevBase + h) = p := by
    rw [hinv.prev_eq h h_in, listPrev_mid L h R hnd]
  have hnx : s.nm (nextBase + h) = nx := by
    rw [hinv.next_eq h h_in, listNext_mid L h R hnd]
  have hL_not_h : h ∉ L := by
    intro hm
    have hndA := List.nodup_append.mp hnd
    exact (hndA.2.2 h hm h List.mem_cons_self) rfl
  have hR_not_h : h ∉ R := by
    intro hm
    have hndA := List.nodup_append.mp hnd
    exact (List.nodup_cons.mp hndA.2.1).1 hm
  have hstep1 : ∃ s1, (arithmeticStep halfUnlinkKernel)^[6] s = s1 ∧
      s1.pc = 6 ∧ s1.halted = false ∧ s1.rm = s.rm ∧
      (∀ r < 90, s1.nr r = s.nr r) ∧
      (∀ r ∈ ([90, 91, 92, 93] : List ℕ), s1.nr r = s.nr r) ∧
      s1.nr 0 = 0 ∧ s1.nr 90 = headAddr ∧ s1.nr 91 = nextBase ∧ s1.nr 92 = prevBase ∧
      s1.nr 93 = h ∧ s1.nr 95 = p ∧ s1.nr 97 = nx ∧
      s1.nm = Function.update (Function.update s.nm (prevBase + h) 0) (nextBase + h) 0 := by
    refine ⟨(arithmeticStep halfUnlinkKernel)^[6] s, rfl, ?_⟩
    have hrun : (arithmeticStep halfUnlinkKernel)^[6] s =
        {s with
          nr := Function.update (Function.update (Function.update (Function.update s.nr
            94 (prevBase + h)) 95 p) 96 (nextBase + h)) 97 nx
          pc := 6
          nm := Function.update (Function.update s.nm (prevBase + h) 0) (nextBase + h) 0} := by
      simp [Function.iterate_succ_apply', arithmeticStep, halfUnlinkKernel, hpc, hh, h0,
        h91, h92, h93, hp, hnx, Function.update_apply]
    rw [hrun]
    refine ⟨rfl, hh, rfl, fun r hr => ?_, fun r hr => ?_, ?_, h90, h91, h92, h93, ?_, ?_, rfl⟩
    · simp [Function.update_apply, (show r ≠ 94 by omega), (show r ≠ 95 by omega),
        (show r ≠ 96 by omega), (show r ≠ 97 by omega)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [Function.update_apply]
    · simp [Function.update_apply, h0]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
  obtain ⟨s1, hs1, hpc1, hh1, hrm1, hr90_1, hrKeep1, h0_1, h90_1, h91_1, h92_1, h93_1, h95_1, h97_1, hnm1⟩ := hstep1
  -- Step 2: from pc = 6 to pc = 11 (2 or 3 steps)
  have hstep2 : ∃ k2 ≤ 3, let s2 := (arithmeticStep halfUnlinkKernel)^[k2] s1
      s2.pc = 11 ∧ s2.halted = false ∧ s2.rm = s.rm ∧
      (∀ r < 90, s2.nr r = s.nr r) ∧
      (∀ r ∈ ([90, 91, 92, 93] : List ℕ), s2.nr r = s.nr r) ∧
      s2.nr 0 = 0 ∧ s2.nr 91 = nextBase ∧ s2.nr 92 = prevBase ∧ s2.nr 93 = h ∧
      s2.nr 95 = p ∧ s2.nr 97 = nx ∧
      s2.nm = (if p = 0 then Function.update s1.nm headAddr nx
        else Function.update s1.nm (nextBase + p) nx) := by
    by_cases hp0 : p = 0
    · refine ⟨3, by decide, ?_⟩
      have hrun : (arithmeticStep halfUnlinkKernel)^[3] s1 =
          {s1 with pc := 11, nm := Function.update s1.nm headAddr nx} := by
        simp [Function.iterate_succ_apply', arithmeticStep, halfUnlinkKernel, hpc1, hh1,
          h0_1, h90_1, h95_1, h97_1, hp0]
      rw [hrun]
      exact ⟨rfl, hh1, hrm1, hr90_1, hrKeep1, h0_1, h91_1, h92_1, h93_1, h95_1, h97_1,
        by simp [hp0]⟩
    · have hpPos : 0 < p := Nat.pos_of_ne_zero hp0
      refine ⟨3, by decide, ?_⟩
      have hrun : (arithmeticStep halfUnlinkKernel)^[3] s1 =
          {s1 with
            pc := 11
            nr := Function.update s1.nr 98 (nextBase + p)
            nm := Function.update s1.nm (nextBase + p) nx} := by
        simp [Function.iterate_succ_apply', arithmeticStep, halfUnlinkKernel, hpc1, hh1,
          h0_1, h91_1, h95_1, h97_1, hpPos.not_ge]
      rw [hrun]
      refine ⟨rfl, hh1, hrm1, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [hp0]⟩
      · simp [Function.update_apply, (show r ≠ 98 by omega), hr90_1 r hr]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp [Function.update_apply, hrKeep1]
      · simp [Function.update_apply, h0_1]
      · simp [Function.update_apply, h91_1]
      · simp [Function.update_apply, h92_1]
      · simp [Function.update_apply, h93_1]
      · simp [Function.update_apply, h95_1]
      · simp [Function.update_apply, h97_1]
  obtain ⟨k2, hk2, hpc2, hh2, hrm2, hr90_2, hrKeep2, h0_2, h91_2, h92_2, h93_2, h95_2, h97_2, hnm2⟩ := hstep2
  -- Step 3: from pc = 11 to pc = 14 (1 or 3 steps)
  let s2 := (arithmeticStep halfUnlinkKernel)^[k2] s1
  change s2.pc = 11 at hpc2
  change s2.halted = false at hh2
  change s2.rm = s.rm at hrm2
  change ∀ r < 90, s2.nr r = s.nr r at hr90_2
  change ∀ r ∈ ([90, 91, 92, 93] : List ℕ), s2.nr r = s.nr r at hrKeep2
  change s2.nr 0 = 0 at h0_2
  change s2.nr 91 = nextBase at h91_2
  change s2.nr 92 = prevBase at h92_2
  change s2.nr 93 = h at h93_2
  change s2.nr 95 = p at h95_2
  change s2.nr 97 = nx at h97_2
  change s2.nm = _ at hnm2
  have hstep3 : ∃ k3 ≤ 3, let a := (arithmeticStep halfUnlinkKernel)^[k3] s2
      a.pc = 14 ∧ a.halted = false ∧ a.rm = s.rm ∧
      (∀ r < 90, a.nr r = s.nr r) ∧
      (∀ r ∈ ([90, 91, 92, 93] : List ℕ), a.nr r = s.nr r) ∧
      a.nm = (if nx = 0 then s2.nm else Function.update s2.nm (prevBase + nx) p) := by
    by_cases hnx0 : nx = 0
    · refine ⟨1, by decide, ?_⟩
      have hrun : (arithmeticStep halfUnlinkKernel)^[1] s2 = {s2 with pc := 14} := by
        simp [Function.iterate_one, arithmeticStep, halfUnlinkKernel, hpc2, hh2, h0_2, h97_2, hnx0]
      rw [hrun]
      exact ⟨rfl, hh2, hrm2, hr90_2, hrKeep2, by simp [hnx0]⟩
    · have hnxPos : 0 < nx := Nat.pos_of_ne_zero hnx0
      refine ⟨3, by decide, ?_⟩
      have hrun : (arithmeticStep halfUnlinkKernel)^[3] s2 =
          {s2 with
            pc := 14
            nr := Function.update s2.nr 99 (prevBase + nx)
            nm := Function.update s2.nm (prevBase + nx) p} := by
        simp [Function.iterate_succ_apply', arithmeticStep, halfUnlinkKernel, hpc2, hh2,
          h0_2, h92_2, h95_2, h97_2, hnxPos.not_ge, Function.update_apply]
      rw [hrun]
      refine ⟨rfl, hh2, hrm2, fun r hr => ?_, fun r hr => ?_, by simp [hnx0]⟩
      · dsimp only
        rw [Function.update_of_ne (by omega : r ≠ 99)]
        exact hr90_2 r hr
      · have hrne : r ≠ 99 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> omega
        dsimp only
        rw [Function.update_of_ne hrne]
        exact hrKeep2 r hr
  obtain ⟨k3, hk3, hpc3, hh3, hrm3, hr90_3, hrKeep3, hnm3⟩ := hstep3
  refine ⟨k3 + (k2 + 6), by omega, ?_⟩
  have hcomp : (arithmeticStep halfUnlinkKernel)^[k3 + (k2 + 6)] s =
      (arithmeticStep halfUnlinkKernel)^[k3] s2 := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hs1]
  rw [hcomp]
  refine ⟨hpc3, hh3, hrm3, hr90_3, hrKeep3, ?_, ?_, ?_, fun addr a1 a2 a3 a4 a5 => ?_⟩
  -- Check HalfListInv (L ++ R)
  · have hhead : ((arithmeticStep halfUnlinkKernel)^[k3] s2).nm headAddr = (L ++ R).headD 0 := by
      rw [hnm3]
      have hhead1 : s1.nm headAddr = s.nm headAddr := by
        rw [hnm1, Function.update_of_ne (hdisjHeadNext h hbnd), Function.update_of_ne (hdisjHeadPrev h hbnd)]
      have hhead2 : s2.nm headAddr = if p = 0 then nx else s.nm headAddr := by
        rw [hnm2]
        by_cases hp0 : p = 0
        · simp [hp0]
        · simp [hp0, Function.update_of_ne (hdisjHeadNext p (hp_bnd hp0)), hhead1]
      have hhead3 : (if nx = 0 then s2.nm else Function.update s2.nm (prevBase + nx) p) headAddr = s2.nm headAddr := by
        by_cases hnx0 : nx = 0
        · simp [hnx0]
        · simp [hnx0, Function.update_of_ne (hdisjHeadPrev nx (hnx_bnd hnx0))]
      rw [hhead3, hhead2]
      cases L with
      | nil =>
        have hp0 : p = 0 := rfl
        simp [hp0, nx]
      | cons a as =>
        have hp_mem : p ∈ a :: as := getLastD_mem_cons a as
        have hp0 : p ≠ 0 := (hinv.pos p (List.mem_append_left (h :: R) hp_mem)).ne'
        simp [hp0, hinv.head_eq]
    have hnext_inv : ∀ x ∈ L ++ R,
        ((arithmeticStep halfUnlinkKernel)^[k3] s2).nm (nextBase + x) = listNext (L ++ R) x := by
      intro x hx
      have hx_in : x ∈ L ++ h :: R := hsubLR.subset hx
      have hxpos : 0 < x := hinv.pos x hx_in
      have hxb : x < bound := helb x hx_in
      have hxh : x ≠ h := by
        intro hc; subst x
        rcases List.mem_append.mp hx with hm | hm <;> [exact hL_not_h hm; exact hR_not_h hm]
      rw [listNext_remove L h R hnd hxpos hx, hnm3]
      change _ = if x = p then nx else listNext (L ++ h :: R) x
      have hstep_nx : (if nx = 0 then s2.nm else Function.update s2.nm (prevBase + nx) p) (nextBase + x) =
          s2.nm (nextBase + x) := by
        by_cases hnx0 : nx = 0
        · simp [hnx0]
        · simp [hnx0, Function.update_of_ne (hdisjNextPrev x hxb nx (hnx_bnd hnx0))]
      rw [hstep_nx, hnm2]
      have hs1_x : s1.nm (nextBase + x) = s.nm (nextBase + x) := by
        rw [hnm1, Function.update_of_ne (by omega), Function.update_of_ne (hdisjNextPrev x hxb h hbnd)]
      by_cases hp0 : p = 0
      · have hxp0 : x ≠ 0 := hxpos.ne'
        simp only [hp0, ↓reduceIte]
        rw [if_neg hxp0, Function.update_of_ne (hdisjHeadNext x hxb).symm, hs1_x, hinv.next_eq x hx_in]
      · simp only [hp0, ↓reduceIte]
        by_cases hxp : x = p
        · subst x; simp
        · rw [Function.update_of_ne (by omega), hs1_x, hinv.next_eq x hx_in, if_neg hxp]
    have hprev_inv : ∀ x ∈ L ++ R,
        ((arithmeticStep halfUnlinkKernel)^[k3] s2).nm (prevBase + x) = listPrev (L ++ R) x := by
      intro x hx
      have hx_in : x ∈ L ++ h :: R := hsubLR.subset hx
      have hxpos : 0 < x := hinv.pos x hx_in
      have hxb : x < bound := helb x hx_in
      have hxh : x ≠ h := by
        intro hc; subst x
        rcases List.mem_append.mp hx with hm | hm <;> [exact hL_not_h hm; exact hR_not_h hm]
      rw [listPrev_remove L h R hnd hxpos hx, hnm3]
      change _ = if x = nx then p else listPrev (L ++ h :: R) x
      have hs1_x : s1.nm (prevBase + x) = s.nm (prevBase + x) := by
        rw [hnm1, Function.update_of_ne (hdisjNextPrev h hbnd x hxb).symm, Function.update_of_ne (by omega)]
      have hs2_x : s2.nm (prevBase + x) = s.nm (prevBase + x) := by
        rw [hnm2]
        by_cases hp0 : p = 0
        · simp [hp0, Function.update_of_ne (hdisjHeadPrev x hxb).symm, hs1_x]
        · simp [hp0, Function.update_of_ne (hdisjNextPrev p (hp_bnd hp0) x hxb).symm, hs1_x]
      by_cases hnx0 : nx = 0
      · have hxnx : x ≠ nx := by rw [hnx0]; exact hxpos.ne'
        rw [if_pos hnx0, if_neg hxnx, hs2_x, hinv.prev_eq x hx_in]
      · simp only [hnx0, ↓reduceIte]
        by_cases hxnx : x = nx
        · subst x; simp
        · rw [Function.update_of_ne (by omega), hs2_x, hinv.prev_eq x hx_in, if_neg hxnx]
    exact ⟨hnd.sublist hsubLR, fun x hx => hinv.pos x (hsubLR.subset hx), hhead, hnext_inv, hprev_inv⟩
  -- a.nm (nextBase + h) = 0
  · rw [hnm3]
    have hnx_ne_h : nx ≠ h := by
      cases R with
      | nil => exact (hinv.pos h h_in).ne'.symm
      | cons b bs => exact fun hc => hR_not_h (by change b = h at hc; exact hc ▸ List.mem_cons_self)
    have hs1_nh : s1.nm (nextBase + h) = 0 := by rw [hnm1]; simp
    have hs2_nh : s2.nm (nextBase + h) = 0 := by
      rw [hnm2]
      by_cases hp0 : p = 0
      · simp [hp0, Function.update_of_ne (hdisjHeadNext h hbnd).symm, hs1_nh]
      · have hne : h ≠ p := by
          cases L with
          | nil => exact (hinv.pos h h_in).ne'
          | cons a as => exact fun hc => hL_not_h (hc ▸ getLastD_mem_cons a as)
        simp [hp0, Function.update_of_ne (show nextBase + h ≠ nextBase + p by omega), hs1_nh]
    by_cases hnx0 : nx = 0
    · simp [hnx0, hs2_nh]
    · simp [hnx0, Function.update_of_ne (hdisjNextPrev h hbnd nx (hnx_bnd hnx0)), hs2_nh]
  -- a.nm (prevBase + h) = 0
  · rw [hnm3]
    have hs1_ph : s1.nm (prevBase + h) = 0 := by
      rw [hnm1, Function.update_of_ne (hdisjNextPrev h hbnd h hbnd).symm]
      simp
    have hs2_ph : s2.nm (prevBase + h) = 0 := by
      rw [hnm2]
      by_cases hp0 : p = 0
      · simp [hp0, Function.update_of_ne (hdisjHeadPrev h hbnd).symm, hs1_ph]
      · simp [hp0, Function.update_of_ne (hdisjNextPrev p (hp_bnd hp0) h hbnd).symm, hs1_ph]
    by_cases hnx0 : nx = 0
    · simp [hnx0, hs2_ph]
    · have hne : h ≠ nx := by
        cases R with
        | nil => simp [nx] at hnx0
        | cons b bs => exact fun hc => hR_not_h (by simp [nx, hc])
      simp [hnx0, Function.update_of_ne (show prevBase + h ≠ prevBase + nx by omega), hs2_ph]
  -- Frame outside modified addresses
  · rw [hnm3]
    have hstep3_eq : (if nx = 0 then s2.nm else Function.update s2.nm (prevBase + nx) p) addr = s2.nm addr := by
      split
      · rfl
      · rw [Function.update_of_ne a5]
    have hstep2_eq : s2.nm addr = s1.nm addr := by
      rw [hnm2]
      split
      · rw [Function.update_of_ne a1]
      · rw [Function.update_of_ne a4]
    have hstep1_eq : s1.nm addr = s.nm addr := by
      rw [hnm1, Function.update_of_ne a2, Function.update_of_ne a3]
    rw [hstep3_eq, hstep2_eq, hstep1_eq]

end AdaptiveRefresh.Main.RAMImplementation


