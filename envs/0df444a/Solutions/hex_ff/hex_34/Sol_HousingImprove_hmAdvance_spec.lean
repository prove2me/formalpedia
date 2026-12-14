-- Prove2me | solution 1 for HousingImprove.hmAdvance_spec
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T18:22:40.927356+00:00
-- url     : https://prove2.me/submissions/639fec81-bbb3-45ae-ade1-882d7d96f4ad

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Definitions.hex_e2.hex_b3.Def_HousingImprove_hmImproveProg
import Theorems.hex_c4.hex_f8.Thm_HousingImprove_preprocess_spec
import Theorems.hex_91.hex_5f.Thm_HousingImprove_proposition_2

open HousingImprove

namespace HMAdvanceProof

lemma run_pure {α : Type} (a : α) (c : ℕ) : (pure a : Prog α).run c = (a, c) := rfl
lemma run_bind {α β : Type} (p : Prog α) (f : α → Prog β) (c : ℕ) :
    (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := rfl
lemma run_tick (k c : ℕ) : (tick k).run c = ((), c + k) := rfl
lemma run_opn {α : Type} (k : ℕ) (a : α) (c : ℕ) : (opn k a).run c = (a, c + k) := rfl
lemma run_rd {α : Type} (A : Array α) (i : ℕ) (d : α) (c : ℕ) :
    (rd A i d).run c = (A.getD i d, c + 1) := rfl
lemma run_wr {α : Type} (A : Array α) (i : ℕ) (v : α) (c : ℕ) :
    (wr A i v).run c = (A.setIfInBounds i v, c + 1) := rfl
lemma run_push {α : Type} (A : Array α) (v : α) (c : ℕ) :
    (push A v).run c = (A.push v, c + 1) := rfl
lemma run_pop {α : Type} (A : Array α) (c : ℕ) :
    (pop A).run c = ((A.back?, A.pop), c + 1) := rfl

lemma forL_ind_aux {α β : Type} (l : List α) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    ∀ suf pre b c, pre ++ suf = l → P pre suf b c →
      P l [] ((forL suf b f).run c).1 ((forL suf b f).run c).2
  | [], pre, b, c, hpre, hP => by
    simp only [List.append_nil] at hpre; subst hpre; exact hP
  | a :: suf, pre, b, c, hpre, hP => by
    have h1 := hstep pre a suf b c hpre hP
    have hpre' : (pre ++ [a]) ++ suf = l := by simp [List.append_assoc, hpre]
    have hrun : (forL (a :: suf) b f).run c =
        (forL suf ((f b a).run (c + 1)).1 f).run ((f b a).run (c + 1)).2 := rfl
    rw [hrun]
    exact forL_ind_aux l f P hstep suf (pre ++ [a]) _ _ hpre' h1

lemma forL_ind {α β : Type} (l : List α) (b : β) (c : ℕ) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (hinit : P [] l b c)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    P l [] ((forL l b f).run c).1 ((forL l b f).run c).2 :=
  forL_ind_aux l f P hstep l [] b c rfl hinit

lemma whileF_ind {α : Type} (P : ℕ → α → ℕ → Prop) (Q : α → ℕ → Prop)
    (body : α → Prog (Option α))
    (hstep : ∀ m s c, P m s c →
      match (body s).run (c + 1) with
      | (none, c') => Q s c'
      | (some s', c') => ∃ m' < m, P m' s' c') :
    ∀ fuel m s c, m < fuel → P m s c →
      Q ((whileF fuel s body).run c).1 ((whileF fuel s body).run c).2
  | 0, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, m, s, c, hlt, hP => by
    rw [whileF, run_bind, run_tick, run_bind]
    have h := hstep m s c hP
    cases hb : (body s).run (c + 1) with
    | mk opt c' =>
      rw [hb] at h
      cases opt with
      | none => simp only [run_pure]; exact h
      | some s' =>
        obtain ⟨m', hm', hP'⟩ := h
        exact whileF_ind P Q body hstep fuel m' s' c' (by omega) hP'

lemma getD_setIfInBounds {α : Type} (A : Array α) (i j : ℕ) (v d : α) :
    (A.setIfInBounds i v).getD j d = if j = i ∧ i < A.size then v else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Ne.symm hji]
  · simp [Array.getD, hi, Array.setIfInBounds]

lemma back?_none_iff {α : Type} (A : Array α) : A.back? = none ↔ A.toList = [] := by
  cases A with | mk l => simp [Array.back?]

lemma back?_some_toList {α : Type} (A : Array α) (x : α) (h : A.back? = some x) :
    A.toList = A.pop.toList ++ [x] := by
  cases A with
  | mk l =>
    cases l using List.reverseRecOn with
    | nil => simp [Array.back?] at h
    | append_singleton l' y =>
      simp only [Array.back?, List.size_toArray, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, Array.getElem?_eq_getElem (by simp : l'.length < (l' ++ [y]).length),
        Option.some.injEq] at h
      have hy : y = x := by simpa using h
      subst hy; simp [Array.pop]

structure ValidFlat {n : ℕ} (H : Market (Fin n)) (I : HassePres n) (F : Flat) : Prop where
  off_size : F.off.size = n + 1
  gid_size : F.gid.size = F.M
  own_size : F.own.size = F.M
  upF_size : F.upF.size = F.M
  dnF_size : F.dnF.size = F.M
  off_zero : F.off.getD 0 0 = 0
  off_n : F.off.getD n 0 = F.M
  off_step : ∀ a : Fin n, F.off.getD (a.val + 1) 0 = F.off.getD a.val 0 + (I.verts a).length
  node_spec : ∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
    let v := F.off.getD a.val 0 + i
    v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = ((I.verts a)[i]).val
  upF_nodup : ∀ v < F.M, (F.upF.getD v #[]).toList.Nodup
  dnF_nodup : ∀ v < F.M, (F.dnF.getD v #[]).toList.Nodup
  upF_spec : ∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length) (w : ℕ),
    w ∈ (F.upF.getD (F.off.getD a.val 0 + i) #[]).toList ↔
      ∃ (j : ℕ) (hj : j < (I.verts a).length),
        w = F.off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]
  dnF_iff : ∀ v < F.M, ∀ w,
    v ∈ (F.dnF.getD w #[]).toList ↔ w < F.M ∧ w ∈ (F.upF.getD v #[]).toList
  dnF_lt : ∀ w < F.M, ∀ v ∈ (F.dnF.getD w #[]).toList, v < F.M
  size_eq : F.M + ∑ v : Fin F.M, (F.upF.getD v.val #[]).size = I.size
  dnF_sum_eq : ∑ v : Fin F.M, (F.dnF.getD v.val #[]).size =
    ∑ v : Fin F.M, (F.upF.getD v.val #[]).size

lemma validFlat_of_preprocess0 {n : ℕ} (H : Market (Fin n)) (I : HassePres n)
    (hI : Represents I H) : ValidFlat H I ((preprocess I).run 0).1 := by
  have h := preprocess_spec n H I 0 hI
  rcases h with ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

lemma node_decomp {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) :
    ∃ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
      v = F.off.getD a.val 0 + i ∧
      F.own.getD v 0 = a.val ∧
      F.gid.getD v 0 = ((I.verts a)[i]).val := by
  have aux : ∀ k ≤ n, v < F.off.getD k 0 →
      ∃ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
        v = F.off.getD a.val 0 + i := by
    intro k hk
    induction k with
    | zero => rw [hF.off_zero]; omega
    | succ k ih =>
      intro hv'
      by_cases hlt : v < F.off.getD k 0
      · exact ih (by omega) hlt
      · have hstep := hF.off_step ⟨k, by omega⟩
        dsimp only at hstep
        refine ⟨⟨k, by omega⟩, v - F.off.getD k 0, by omega, by dsimp only; omega⟩
  obtain ⟨a, i, hi, hv_eq⟩ := aux n le_rfl (by rw [hF.off_n]; exact hv)
  have hsp := hF.node_spec a i hi
  rw [← hv_eq] at hsp
  exact ⟨a, i, hi, hv_eq, hsp.2.1, hsp.2.2⟩

lemma node_own_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.own.getD v 0 < n := by
  obtain ⟨a, _, _, _, hown, _⟩ := node_decomp hF hv; rw [hown]; exact a.isLt

lemma node_gid_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.gid.getD v 0 < n := by
  obtain ⟨a, i, hi, _, _, hgid⟩ := node_decomp hF hv; rw [hgid]; exact ((I.verts a)[i]).isLt

lemma node_acc {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) :
    H.Acceptable ⟨F.own.getD v 0, node_own_lt hF hv⟩ ⟨F.gid.getD v 0, node_gid_lt hF hv⟩ := by
  obtain ⟨a, i, hi, _, hown, hgid⟩ := node_decomp hF hv
  have h1 : (⟨F.own.getD v 0, node_own_lt hF hv⟩ : Fin n) = a := Fin.ext hown
  have h2 : (⟨F.gid.getD v 0, node_gid_lt hF hv⟩ : Fin n) = (I.verts a)[i] := Fin.ext hgid
  rw [h1, h2]
  exact ((hI a).2.1 _).mp (List.getElem_mem hi)

lemma node_inj {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) {u v : ℕ} (hu : u < F.M) (hv : v < F.M)
    (hown : F.own.getD u 0 = F.own.getD v 0) (hgid : F.gid.getD u 0 = F.gid.getD v 0) :
    u = v := by
  obtain ⟨a1, i1, hi1, hu_eq, hown1, hgid1⟩ := node_decomp hF hu
  obtain ⟨a2, i2, hi2, hv_eq, hown2, hgid2⟩ := node_decomp hF hv
  have ha : a1 = a2 := Fin.ext (by omega)
  subst ha
  have hget : (I.verts a1)[i1] = (I.verts a1)[i2] := Fin.ext (by omega)
  have hi : i1 = i2 := (List.Nodup.getElem_inj_iff (hI a1).1).mp hget
  rw [hu_eq, hv_eq, hi]

lemma exists_node_of_acc {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (a b : Fin n) (hacc : H.Acceptable a b) :
    ∃ v < F.M, F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = b.val := by
  have hmem : b ∈ I.verts a := ((hI a).2.1 b).mpr hacc
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hsp := hF.node_spec a i hi
  exact ⟨F.off.getD a.val 0 + i, hsp.1, hsp.2.1, by rw [hsp.2.2, hget]⟩

def Covers {n : ℕ} (H : Market (Fin n)) (a b c : Fin n) : Prop :=
  H.lt a b c ∧ ¬ ∃ z, H.lt a b z ∧ H.lt a z c

lemma upF_mem_iff {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) (w : ℕ) :
    w ∈ (F.upF.getD v #[]).toList ↔
      ∃ hw : w < F.M, F.own.getD w 0 = F.own.getD v 0 ∧
        Covers H ⟨F.own.getD v 0, node_own_lt hF hv⟩
          ⟨F.gid.getD v 0, node_gid_lt hF hv⟩
          ⟨F.gid.getD w 0, node_gid_lt hF hw⟩ := by
  obtain ⟨a, i, hi, hv_eq, hown_v, hgid_v⟩ := node_decomp hF hv
  have h1 : (⟨F.own.getD v 0, node_own_lt hF hv⟩ : Fin n) = a := Fin.ext hown_v
  have h2 : (⟨F.gid.getD v 0, node_gid_lt hF hv⟩ : Fin n) = (I.verts a)[i] := Fin.ext hgid_v
  rw [h1, h2]
  constructor
  · intro hw
    rw [hv_eq] at hw
    obtain ⟨j, hj, hw_eq, hup⟩ := (hF.upF_spec a i hi w).mp hw
    have hsp := hF.node_spec a j hj
    rw [← hw_eq] at hsp
    refine ⟨hsp.1, by rw [hsp.2.1, hown_v], ?_⟩
    have h3 : (⟨F.gid.getD w 0, node_gid_lt hF hsp.1⟩ : Fin n) = (I.verts a)[j] := Fin.ext hsp.2.2
    rw [h3]
    exact (((hI a).2.2.1 ((I.verts a)[i]) _).mp hup).2
  · rintro ⟨hw, hown_w, hcov⟩
    obtain ⟨a', j, hj, hw_eq, hown_w', hgid_w'⟩ := node_decomp hF hw
    have ha : a' = a := Fin.ext (by omega)
    subst a'
    have h3 : (⟨F.gid.getD w 0, node_gid_lt hF hw⟩ : Fin n) = (I.verts a)[j] := Fin.ext hgid_w'
    rw [h3] at hcov
    have hacc_i : H.Acceptable a (I.verts a)[i] := ((hI a).2.1 _).mp (List.getElem_mem hi)
    have hup : (I.verts a)[j] ∈ I.up a (I.verts a)[i] :=
      ((hI a).2.2.1 _ _).mpr ⟨hacc_i, hcov.1, hcov.2⟩
    rw [hv_eq]
    exact (hF.upF_spec a i hi w).mpr ⟨j, hj, hw_eq, hup⟩

lemma dnF_mem_iff {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) {w : ℕ} (hw : w < F.M) (v : ℕ) :
    v ∈ (F.dnF.getD w #[]).toList ↔
      ∃ hv : v < F.M, F.own.getD v 0 = F.own.getD w 0 ∧
        Covers H ⟨F.own.getD w 0, node_own_lt hF hw⟩
          ⟨F.gid.getD v 0, node_gid_lt hF hv⟩
          ⟨F.gid.getD w 0, node_gid_lt hF hw⟩ := by
  constructor
  · intro hv_dn
    have hv : v < F.M := hF.dnF_lt w hw v hv_dn
    have hw_up : w ∈ (F.upF.getD v #[]).toList := ((hF.dnF_iff v hv w).mp hv_dn).2
    obtain ⟨_, hown_w, hcov⟩ := (upF_mem_iff hI hF hv w).mp hw_up
    refine ⟨hv, hown_w.symm, ?_⟩
    have ha : (⟨F.own.getD w 0, node_own_lt hF hw⟩ : Fin n) =
        ⟨F.own.getD v 0, node_own_lt hF hv⟩ := Fin.ext hown_w
    rw [ha]; exact hcov
  · rintro ⟨hv, hown_v, hcov⟩
    refine (hF.dnF_iff v hv w).mpr ⟨hw, (upF_mem_iff hI hF hv w).mpr ⟨hw, hown_v.symm, ?_⟩⟩
    have ha : (⟨F.own.getD v 0, node_own_lt hF hv⟩ : Fin n) =
        ⟨F.own.getD w 0, node_own_lt hF hw⟩ := Fin.ext hown_v
    rw [ha]; exact hcov

lemma exists_cover_up {n : ℕ} (H : Market (Fin n)) (a b c : Fin n) (hlt : H.lt a b c) :
    ∃ d : Fin n, (d = b ∨ H.lt a b d) ∧ Covers H a d c := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun x => (x = b ∨ H.lt a b x) ∧ H.lt a x c)
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hlt⟩
  have aux : ∀ k, ∀ x ∈ S, (S.filter (fun y => H.lt a x y)).card ≤ k →
      ∃ d ∈ S, ∀ y ∈ S, ¬ H.lt a d y := by
    intro k
    induction k with
    | zero =>
      intro x hx hcard
      refine ⟨x, hx, fun y hy hxy => ?_⟩
      have : 0 < (S.filter (fun y => H.lt a x y)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
      omega
    | succ k ih =>
      intro x hx hcard
      by_cases hex : ∃ y ∈ S, H.lt a x y
      · obtain ⟨y, hy, hxy⟩ := hex
        have hsub : S.filter (fun z => H.lt a y z) ⊂ S.filter (fun z => H.lt a x z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun heq => ?_⟩
          · rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, (H.isStrictOrder a).trans _ _ _ hxy hz.2⟩
          · have : y ∈ S.filter (fun z => H.lt a x z) := Finset.mem_filter.mpr ⟨hy, hxy⟩
            rw [← heq, Finset.mem_filter] at this
            exact (H.isStrictOrder a).irrefl _ this.2
        have hlt_card := Finset.card_lt_card hsub
        exact ih y hy (by omega)
      · push Not at hex; exact ⟨x, hx, hex⟩
  obtain ⟨d, hdS, hmax⟩ := aux S.card b hbS (Finset.card_le_card (Finset.filter_subset _ _))
  rw [Finset.mem_filter] at hdS
  refine ⟨d, hdS.2.1, hdS.2.2, fun ⟨z, hdz, hzc⟩ => ?_⟩
  have hzS : z ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, hzc⟩
    rcases hdS.2.1 with rfl | hbd
    · exact Or.inr hdz
    · exact Or.inr ((H.isStrictOrder a).trans _ _ _ hbd hdz)
  exact hmax z hzS hdz

lemma imp_props {N : Type*} {p : N} {H H' : Market N} (hH : IsPImprovement p H H') :
    H'.lt p = H.lt p ∧
    (∀ a b c, b ≠ p → c ≠ p → (H'.lt a b c ↔ H.lt a b c)) ∧
    (∀ a b, H.lt a b p → H'.lt a b p) ∧
    (∀ a b, H'.lt a p b → H.lt a p b) := by
  obtain ⟨qs, hqs⟩ := hH
  induction qs generalizing H with
  | nil =>
    cases hqs
    exact ⟨rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ h => h, fun _ _ h => h⟩
  | cons q qs ih =>
    obtain ⟨H1, ⟨hqp, hother, hne, hltp, hplt⟩, hrest⟩ := hqs
    obtain ⟨hp1, hne1, hltp1, hplt1⟩ := ih hrest
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp1, hother p (Ne.symm hqp)]
    · intro a b c hbp hcp
      rw [hne1 a b c hbp hcp]
      by_cases haq : a = q
      · subst haq; exact hne b c hbp hcp
      · rw [hother a haq]
    · intro a b h
      apply hltp1
      by_cases haq : a = q
      · subst haq; exact hltp b h
      · rw [hother a haq]; exact h
    · intro a b h
      have h1 := hplt1 a b h
      by_cases haq : a = q
      · subst haq; exact hplt b h1
      · rw [hother a haq] at h1; exact h1

lemma imp_acc_ne_p {N : Type*} {p : N} {H H' : Market N} (hH : IsPImprovement p H H')
    (a b : N) (hbp : b ≠ p) : H'.Acceptable a b ↔ H.Acceptable a b := by
  obtain ⟨hp, hne, _, _⟩ := imp_props hH
  by_cases hap : a = p
  · subst hap; simp [Market.Acceptable, hp]
  · simp [Market.Acceptable, hne a b a hbp hap]

lemma not_lt_p_of_Y {n : ℕ} {H H' : Market (Fin n)} {p : Fin n} {X : Equiv.Perm (Fin n)}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} (hs : HMReachable H' X p (Qset H' X p) s)
    (a : Fin n) (hap : a ≠ p) (ha_al : Sum.inl a ∉ s.R)
    (y : Tilde (Qset H' X p)) (hYa : s.Y (.inl a) = some y) :
    ¬ H'.lt a (tildeIota p y) p := by
  have hQ : IsQChoice H H' X p (Qset H' X p) := ⟨fun _ h1 _ h2 => ⟨h1, h2⟩, Set.Subset.rfl⟩
  by_cases haQ : a ∈ Qset H' X p
  · have hinit : (hmInit X (Qset H' X p)).Y (.inl a) = some (.inr ⟨a, haQ⟩) := by
      simp [hmInit, haQ]
    have hprop := proposition_2 H H' p X hX hH _ hQ (hmInit X (Qset H' X p)) s
      Relation.ReflTransGen.refl hs (.inl a) ha_al (.inr ⟨a, haQ⟩) y hinit hYa
    rcases hprop with rfl | hlt
    · exact (H'.isStrictOrder a).irrefl p
    · intro hlt2
      have h1 : H'.lt a p (tildeIota p y) := by
        rcases hlt with ⟨_, _, hrel⟩ | ⟨hna, _⟩
        · exact hrel
        · exact absurd rfl hna
      exact (H'.isStrictOrder a).irrefl p ((H'.isStrictOrder a).trans _ _ _ h1 hlt2)
  · have hinit : (hmInit X (Qset H' X p)).Y (.inl a) = some (.inl (X a)) := by
      simp [hmInit, haQ]
    have hprop := proposition_2 H H' p X hX hH _ hQ (hmInit X (Qset H' X p)) s
      Relation.ReflTransGen.refl hs (.inl a) ha_al (.inl (X a)) y hinit hYa
    intro hlt2
    apply haQ
    refine ⟨hap, ?_⟩
    rcases hprop with rfl | hlt
    · exact hlt2
    · have h1 : H'.lt a (X a) (tildeIota p y) := by
        rcases hlt with ⟨_, _, hrel⟩ | ⟨hna, _⟩
        · exact hrel
        · exfalso; apply hna
          refine ⟨?_, fun ⟨h, _⟩ => haQ h⟩
          have haccH : H.Acceptable a (X a) := hX.1 a
          by_cases hxp : X a = p
          · rw [hxp]; intro hpa
            exact haccH (hxp ▸ (imp_props hH).2.2.2 a a hpa)
          · exact (imp_acc_ne_p hH a (X a) hxp).mpr haccH
      exact (H'.isStrictOrder a).trans _ _ _ h1 hlt2

private abbrev hmAdvDec (e : ℕ) (cw : Array ℕ × Array ℕ) (w : ℕ) : Prog (Array ℕ × Array ℕ) := do
  let (cnt, work) := cw
  let c ← rd cnt w 0
  let cnt ← wr cnt w (c - 1)
  if c - 1 = 0 ∧ w ≠ e then
    let work ← push work w
    pure (cnt, work)
  else opn 2 (cnt, work)

private lemma hmAdvDec_forL_spec {M : ℕ} (e : ℕ) (l : List ℕ) (cnt0 work0 : Array ℕ) (c0 : ℕ)
    (hl_nd : l.Nodup) (hl_lt : ∀ w ∈ l, w < M)
    (hcnt_sz : cnt0.size = M) (hwk_nd : work0.toList.Nodup)
    (hl_pos : ∀ w ∈ l, 0 < cnt0.getD w 0)
    (hwk_zero : ∀ w ∈ work0.toList, cnt0.getD w 0 = 0) :
    let res := (forL l (cnt0, work0) (hmAdvDec e)).run c0
    res.1.1.size = M ∧
    res.2 ≤ c0 + 5 * l.length ∧
    (∀ v, res.1.1.getD v 0 = cnt0.getD v 0 - if v ∈ l then 1 else 0) ∧
    res.1.2.toList.Nodup ∧
    (∀ w, w ∈ res.1.2.toList ↔ w ∈ work0.toList ∨ (w ∈ l ∧ w ≠ e ∧ cnt0.getD w 0 = 1)) := by
  have hL := forL_ind l (cnt0, work0) c0 (hmAdvDec e)
    (fun pre _ cw c =>
      cw.1.size = M ∧ c ≤ c0 + 5 * pre.length ∧
      (∀ v, cw.1.getD v 0 = cnt0.getD v 0 - if v ∈ pre then 1 else 0) ∧
      cw.2.toList.Nodup ∧
      (∀ w, w ∈ cw.2.toList ↔ w ∈ work0.toList ∨ (w ∈ pre ∧ w ≠ e ∧ cnt0.getD w 0 = 1)))
    ⟨hcnt_sz, by simp, fun v => by simp, hwk_nd, fun w => by simp⟩
    (fun pre b suf cw c hpre ⟨hsz, hc, hget, hnd, hmem⟩ => by
      have hb_l : b ∈ l := by rw [← hpre]; simp
      have hb_lt : b < M := hl_lt b hb_l
      have hb_pos : 0 < cnt0.getD b 0 := hl_pos b hb_l
      have hb_not_pre : b ∉ pre := by
        rw [← hpre] at hl_nd
        intro hm; exact (List.nodup_append.mp hl_nd).2.2 b hm b (List.mem_cons_self ..) rfl
      have hcnt_b : cw.1.getD b 0 = cnt0.getD b 0 := by rw [hget b, if_neg hb_not_pre]; omega
      have hb_not_wk : b ∉ cw.2.toList := by
        intro hm
        rcases (hmem b).mp hm with h1 | ⟨h2, _, _⟩
        · have := hwk_zero b h1; omega
        · exact hb_not_pre h2
      have hget_after : ∀ v, (cw.1.setIfInBounds b (cw.1.getD b 0 - 1)).getD v 0 =
          cnt0.getD v 0 - if v ∈ pre ++ [b] then 1 else 0 := by
        intro v
        rw [getD_setIfInBounds]
        by_cases hvb : v = b
        · subst hvb
          simp only [hsz, hb_lt, and_self, ↓reduceIte, hcnt_b, List.mem_append, List.mem_singleton, or_true]
        · simp only [hvb, false_and, ↓reduceIte, hget v, List.mem_append, List.mem_singleton, or_false]
      by_cases hcond : cw.1.getD b 0 - 1 = 0 ∧ b ≠ e
      · have hstep : (hmAdvDec e cw b).run (c + 1) =
            ((cw.1.setIfInBounds b (cw.1.getD b 0 - 1), cw.2.push b), c + 4) := by
          rw [hmAdvDec, run_bind, run_rd]; dsimp only
          rw [run_bind, run_wr]; dsimp only
          rw [if_pos hcond, run_bind, run_push, run_pure]
        rw [hstep]
        have hb_eq1 : cnt0.getD b 0 = 1 := by omega
        refine ⟨by simp [hsz], by simp; omega, hget_after, ?_, ?_⟩
        · rw [Array.toList_push, List.nodup_append]
          exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hb_not_wk hx⟩
        · intro w
          rw [Array.toList_push, List.mem_append, List.mem_singleton, hmem w]
          constructor
          · rintro ((h1 | ⟨h2, h3, h4⟩) | rfl)
            · exact Or.inl h1
            · exact Or.inr ⟨List.mem_append_left _ h2, h3, h4⟩
            · exact Or.inr ⟨by simp, hcond.2, hb_eq1⟩
          · rintro (h1 | ⟨h2, h3, h4⟩)
            · exact Or.inl (Or.inl h1)
            · rw [List.mem_append, List.mem_singleton] at h2
              rcases h2 with h2 | rfl
              · exact Or.inl (Or.inr ⟨h2, h3, h4⟩)
              · exact Or.inr rfl
      · have hstep : (hmAdvDec e cw b).run (c + 1) =
            ((cw.1.setIfInBounds b (cw.1.getD b 0 - 1), cw.2), c + 5) := by
          simp only [hmAdvDec, run_bind, run_rd, run_wr, hcond, ↓reduceIte, run_opn]
        rw [hstep]
        refine ⟨by simp [hsz], by simp; omega, hget_after, hnd, ?_⟩
        intro w
        rw [hmem w]
        constructor
        · rintro (h1 | ⟨h2, h3, h4⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨List.mem_append_left _ h2, h3, h4⟩
        · rintro (h1 | ⟨h2, h3, h4⟩)
          · exact Or.inl h1
          · rw [List.mem_append, List.mem_singleton] at h2
            rcases h2 with h2 | rfl
            · exact Or.inr ⟨h2, h3, h4⟩
            · exfalso; exact hcond ⟨by omega, h3⟩)
  exact hL

private abbrev hmAdvBody (F : Flat) (e : ℕ) (st : Array ℕ × Array ℕ × Array Bool) :
    Prog (Option (Array ℕ × Array ℕ × Array Bool)) := do
  let (cnt, work, inReg) := st
  let (top, work) ← pop work
  match top with
  | none => pure none
  | some v => do
    let inReg ← wr inReg v false
    let outs ← rd F.upF v #[]
    let (cnt, work) ← forL outs.toList (cnt, work) (hmAdvDec e)
    pure (some (cnt, work, inReg))

private lemma filter_length_sdiff_insert {α : Type*} [DecidableEq α] (l : List α)
    (P : α → Bool) (x : α) (hnd : l.Nodup) (hPx : P x = true) :
    (l.filter (fun u => P u && decide (u ≠ x))).length =
    (l.filter P).length - if x ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hih := ih hnd.2
    rw [List.filter_cons, List.filter_cons]
    by_cases hax : a = x
    · subst hax
      simp only [hPx, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, List.mem_cons, true_or]
      rw [if_neg hnd.1] at hih
      simp only [Nat.sub_zero] at hih
      rw [hih]; omega
    · have hmem : (x ∈ a :: t) ↔ (x ∈ t) := by simp [Ne.symm hax]
      have hne : decide (a ≠ x) = true := decide_eq_true hax
      rw [hne, Bool.and_true]
      cases hPa : P a
      · simp only [Bool.false_eq_true, ↓reduceIte, hmem]; exact hih
      · simp only [↓reduceIte, List.length_cons, hmem]
        by_cases hxt : x ∈ t
        · have hpos : 0 < (t.filter P).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hxt, hPx⟩)
          rw [if_pos hxt] at hih ⊢; omega
        · rw [if_neg hxt] at hih ⊢; omega

private lemma exists_min_in_finset {n : ℕ} (H : Market (Fin n)) (a : Fin n)
    {S : Finset (Fin n)} (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ H.lt a y x := by
  classical
  have aux : ∀ k, ∀ x ∈ S, (S.filter (fun y => H.lt a y x)).card ≤ k →
      ∃ m ∈ S, ∀ y ∈ S, ¬ H.lt a y m := by
    intro k
    induction k with
    | zero =>
      intro x hx hc
      refine ⟨x, hx, fun y hy hyx => ?_⟩
      have : 0 < (S.filter (fun y => H.lt a y x)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hyx⟩⟩
      omega
    | succ k ih =>
      intro x hx hc
      by_cases hex : ∃ y ∈ S, H.lt a y x
      · obtain ⟨y, hy, hyx⟩ := hex
        have hsub : S.filter (fun z => H.lt a z y) ⊂ S.filter (fun z => H.lt a z x) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun heq => ?_⟩
          · rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, (H.isStrictOrder a).trans _ _ _ hz.2 hyx⟩
          · have : y ∈ S.filter (fun z => H.lt a z x) := Finset.mem_filter.mpr ⟨hy, hyx⟩
            rw [← heq, Finset.mem_filter] at this
            exact (H.isStrictOrder a).irrefl _ this.2
        have hlt := Finset.card_lt_card hsub
        exact ih y hy (by omega)
      · push Not at hex; exact ⟨x, hx, hex⟩
  obtain ⟨x0, hx0⟩ := hne
  exact aux S.card x0 hx0 (Finset.card_le_card (Finset.filter_subset _ _))

open scoped Classical in
private lemma hmAdvWhile_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F)
    (a : Fin n) (e : ℕ) (he_lt : e < F.M) (be : Fin n)
    (hbe : be = ⟨F.gid.getD e 0, node_gid_lt hF he_lt⟩)
    (S_cnt : Array ℕ) (S_inReg : Array Bool) (he_reg : S_inReg.getD e false = true)
    (hir_sz : S_inReg.size = F.M)
    (oldReg Keep Drop : Finset (Fin F.M))
    (holdReg_def : oldReg = Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val ∧ S_inReg.getD v.val false = true))
    (hKeep_def : Keep = oldReg.filter (fun v : Fin F.M => H.lt a be ⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩))
    (hDrop_def : Drop = oldReg.filter (fun v : Fin F.M => v.val ≠ e ∧ ¬ H.lt a be ⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩))
    (he_not_Drop : (⟨e, he_lt⟩ : Fin F.M) ∉ Drop)
    (hkeep_pred : ∀ w ∈ Keep, ∃ u : Fin F.M,
      u.val ∈ (F.dnF.getD w.val #[]).toList ∧ (u.val = e ∨ u ∈ Keep))
    (hup_oldReg : ∀ v ∈ oldReg, ∀ w ∈ (F.upF.getD v.val #[]).toList,
      ∃ hw : w < F.M, ⟨w, hw⟩ ∈ oldReg)
    (cnt1 work1 : Array ℕ) (c1 fuel : ℕ) (hfuel : F.M < fuel)
    (hcnt1_sz : cnt1.size = F.M) (hwk1_nd : work1.toList.Nodup)
    (hcnt1_oth : ∀ v < F.M, F.own.getD v 0 ≠ a.val → cnt1.getD v 0 = S_cnt.getD v 0)
    (hcnt1_oldReg : ∀ v : Fin F.M, v ∈ oldReg →
      cnt1.getD v.val 0 = ((F.dnF.getD v.val #[]).toList.filter (fun u => S_inReg.getD u false)).length)
    (hwk1_iff : ∀ w, w ∈ work1.toList ↔ ∃ hw : w < F.M, ⟨w, hw⟩ ∈ Drop ∧ cnt1.getD w 0 = 0) :
    let res := (whileF fuel (cnt1, work1, S_inReg) (hmAdvBody F e)).run c1
    res.1.1.size = F.M ∧ res.1.2.2.size = F.M ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → res.1.1.getD v 0 = S_cnt.getD v 0) ∧
    (∀ v < F.M, res.1.2.2.getD v false =
      if (∃ hv : v < F.M, ⟨v, hv⟩ ∈ Drop) then false else S_inReg.getD v false) ∧
    (∀ v : Fin F.M, v ∈ oldReg →
      res.1.1.getD v.val 0 = ((F.dnF.getD v.val #[]).toList.filter (fun u => res.1.2.2.getD u false)).length) ∧
    res.2 ≤ c1 + 2 + 4 * Drop.card + 5 * ∑ v ∈ Drop, (F.upF.getD v.val #[]).size := by
  classical
  let WInv (m : ℕ) (st : Array ℕ × Array ℕ × Array Bool) (c : ℕ) : Prop :=
    ∃ Popped : Finset (Fin F.M), Popped ⊆ Drop ∧ m = Drop.card - Popped.card ∧
      st.1.size = F.M ∧ st.2.2.size = F.M ∧ st.2.1.toList.Nodup ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val → st.1.getD v 0 = S_cnt.getD v 0) ∧
      (∀ v < F.M, st.2.2.getD v false =
        if (∃ hv : v < F.M, ⟨v, hv⟩ ∈ Popped) then false else S_inReg.getD v false) ∧
      (∀ v ∈ Popped, ∀ u ∈ (F.dnF.getD v.val #[]).toList, S_inReg.getD u false = true →
        ∃ hu : u < F.M, ⟨u, hu⟩ ∈ Popped) ∧
      (∀ v : Fin F.M, v ∈ oldReg →
        st.1.getD v.val 0 = ((F.dnF.getD v.val #[]).toList.filter (fun u => st.2.2.getD u false)).length) ∧
      (∀ w, w ∈ st.2.1.toList ↔ ∃ hw : w < F.M, ⟨w, hw⟩ ∈ Drop \ Popped ∧ st.1.getD w 0 = 0) ∧
      c ≤ c1 + 4 * Popped.card + 5 * ∑ v ∈ Popped, (F.upF.getD v.val #[]).size
  let WPost (st : Array ℕ × Array ℕ × Array Bool) (c : ℕ) : Prop :=
    st.1.size = F.M ∧ st.2.2.size = F.M ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → st.1.getD v 0 = S_cnt.getD v 0) ∧
    (∀ v < F.M, st.2.2.getD v false =
      if (∃ hv : v < F.M, ⟨v, hv⟩ ∈ Drop) then false else S_inReg.getD v false) ∧
    (∀ v : Fin F.M, v ∈ oldReg →
      st.1.getD v.val 0 = ((F.dnF.getD v.val #[]).toList.filter (fun u => st.2.2.getD u false)).length) ∧
    c ≤ c1 + 2 + 4 * Drop.card + 5 * ∑ v ∈ Drop, (F.upF.getD v.val #[]).size
  refine whileF_ind WInv WPost (hmAdvBody F e) ?_ fuel Drop.card (cnt1, work1, S_inReg) c1
    (by
      have hle : Drop.card ≤ F.M := by
        calc Drop.card ≤ (Finset.univ : Finset (Fin F.M)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = F.M := by simp
      omega)
    ⟨∅, Finset.empty_subset _, by simp, hcnt1_sz, hir_sz, hwk1_nd,
      hcnt1_oth, (fun v hv => by simp), (fun _ h => by cases h), hcnt1_oldReg,
      (fun w => by simp [hwk1_iff w]), by simp⟩
  intro m ⟨cnt, work, inReg⟩ c ⟨Popped, hPsub, hm_eq, hcsz, hirsz, hwk_nd, hcnt_oth, hir_get,
      hPop_cl, hcnt_old, hwk_iff, hc_le⟩
  cases hb : work.back? with
  | none =>
    have hstep : (hmAdvBody F e (cnt, work, inReg)).run (c + 1) = (none, c + 2) := by
      simp only [hmAdvBody, run_bind, run_pop, hb, run_pure]
    rw [hstep]
    have hwk_empty : work.toList = [] := (back?_none_iff work).mp hb
    have hPop_eq : Popped = Drop := by
      apply Finset.Subset.antisymm hPsub
      by_contra hns
      have hne : (Drop \ Popped).Nonempty := Finset.sdiff_nonempty.mpr hns
      obtain ⟨bmin, hbmin_mem, hbmin⟩ := exists_min_in_finset H a (hne.image (fun v => ⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩))
      rw [Finset.mem_image] at hbmin_mem
      obtain ⟨vmin, hvmin_dp, hvmin_gid⟩ := hbmin_mem
      have hvmin_drop : vmin ∈ Drop := (Finset.mem_sdiff.mp hvmin_dp).1
      rw [hDrop_def] at hvmin_drop
      have hvmin_old : vmin ∈ oldReg := (Finset.mem_filter.mp hvmin_drop).1
      have hcnt_0 : cnt.getD vmin.val 0 = 0 := by
        rw [hcnt_old vmin hvmin_old, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u hu_dn
        simp only [Bool.not_eq_true]
        by_contra hu_t
        have hu_t' : inReg.getD u false = true := by
          cases h : inReg.getD u false
          · exact absurd h hu_t
          · rfl
        obtain ⟨hu_lt, hu_own, hcov⟩ := (dnF_mem_iff hI hF vmin.isLt u).mp hu_dn
        rw [hir_get u hu_lt] at hu_t'
        have hu_not_P : (⟨u, hu_lt⟩ : Fin F.M) ∉ Popped := by
          intro hP; simp [hu_lt, hP] at hu_t'
        have hu_reg : S_inReg.getD u false = true := by
          have hnot : ¬ (∃ hu : u < F.M, ⟨u, hu⟩ ∈ Popped) := fun ⟨_, h⟩ => hu_not_P h
          rwa [if_neg hnot] at hu_t'
        have hvmin_own : F.own.getD vmin.val 0 = a.val := by
          rw [holdReg_def] at hvmin_old; exact (Finset.mem_filter.mp hvmin_old).2.1
        have hu_own_a : F.own.getD u 0 = a.val := hu_own.trans hvmin_own
        have hu_old : (⟨u, hu_lt⟩ : Fin F.M) ∈ oldReg := by
          rw [holdReg_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_own_a, hu_reg⟩
        have hlt_uv : H.lt a ⟨F.gid.getD u 0, node_gid_lt hF hu_lt⟩ bmin := by
          have h1 : (⟨F.own.getD vmin.val 0, node_own_lt hF vmin.isLt⟩ : Fin n) = a := Fin.ext hvmin_own
          rw [h1, hvmin_gid] at hcov; exact hcov.1
        have hu_ne_e : u ≠ e := by
          intro hue; subst hue
          exact (Finset.mem_filter.mp hvmin_drop).2.2 (hbe.symm ▸ hvmin_gid.symm ▸ hlt_uv)
        have hu_not_Keep : ¬ H.lt a be ⟨F.gid.getD u 0, node_gid_lt hF hu_lt⟩ := by
          intro hlt_eu
          exact (Finset.mem_filter.mp hvmin_drop).2.2
            (hvmin_gid.symm ▸ (H.isStrictOrder a).trans _ _ _ hlt_eu hlt_uv)
        have hu_dp : (⟨u, hu_lt⟩ : Fin F.M) ∈ Drop \ Popped := by
          rw [Finset.mem_sdiff, hDrop_def]
          exact ⟨Finset.mem_filter.mpr ⟨hu_old, hu_ne_e, hu_not_Keep⟩, hu_not_P⟩
        exact hbmin _ (Finset.mem_image.mpr ⟨⟨u, hu_lt⟩, hu_dp, rfl⟩) hlt_uv
      have := (hwk_iff vmin.val).mpr ⟨vmin.isLt, hvmin_dp, hcnt_0⟩
      rw [hwk_empty] at this; cases this
    subst hPop_eq
    exact ⟨hcsz, hirsz, hcnt_oth, hir_get, hcnt_old, by omega⟩
  | some v =>
    have hwk_tl : work.toList = work.pop.toList ++ [v] := back?_some_toList work v hb
    have hv_wk : v ∈ work.toList := by rw [hwk_tl]; simp
    have hv_not_pop : v ∉ work.pop.toList := by
      rw [hwk_tl, List.nodup_append] at hwk_nd
      intro hm; exact hwk_nd.2.2 v hm v (List.mem_singleton_self _) rfl
    have hpop_nd : work.pop.toList.Nodup := by
      rw [hwk_tl, List.nodup_append] at hwk_nd; exact hwk_nd.1
    obtain ⟨hv_lt, hv_dp, hv_cnt0⟩ := (hwk_iff v).mp hv_wk
    set vf : Fin F.M := ⟨v, hv_lt⟩
    have hv_drop : vf ∈ Drop := (Finset.mem_sdiff.mp hv_dp).1
    have hv_not_P : vf ∉ Popped := (Finset.mem_sdiff.mp hv_dp).2
    have hv_old : vf ∈ oldReg := by rw [hDrop_def] at hv_drop; exact (Finset.mem_filter.mp hv_drop).1
    have hv_reg : S_inReg.getD v false = true := by rw [holdReg_def] at hv_old; exact (Finset.mem_filter.mp hv_old).2.2
    have hv_inReg : inReg.getD v false = true := by
      rw [hir_get v hv_lt]
      have hnot : ¬ (∃ hv : v < F.M, ⟨v, hv⟩ ∈ Popped) := fun ⟨_, h⟩ => hv_not_P h
      rw [if_neg hnot]; exact hv_reg
    let inReg' := inReg.setIfInBounds v false
    have hir'_get : ∀ u < F.M, inReg'.getD u false =
        if (∃ hu : u < F.M, ⟨u, hu⟩ ∈ insert vf Popped) then false else S_inReg.getD u false := by
      intro u hu
      rw [getD_setIfInBounds]
      by_cases huv : u = v
      · subst huv
        rw [if_pos ⟨rfl, by rw [hirsz]; exact hv_lt⟩, if_pos ⟨hu, Finset.mem_insert_self vf Popped⟩]
      · have hne : (⟨u, hu⟩ : Fin F.M) ≠ vf := fun h => huv (congrArg Fin.val h)
        simp only [huv, false_and, ↓reduceIte, hir_get u hu, Finset.mem_insert, hne, false_or]
    have hfor := hmAdvDec_forL_spec (M := F.M) e (F.upF.getD v #[]).toList cnt work.pop (c + 4)
      (hF.upF_nodup v hv_lt)
      (fun w hw => (hup_oldReg vf hv_old w hw).1)
      hcsz hpop_nd
      (fun w hw => by
        obtain ⟨hw_lt, hw_old⟩ := hup_oldReg vf hv_old w hw
        rw [hcnt_old ⟨w, hw_lt⟩ hw_old]
        have hv_dn : v ∈ (F.dnF.getD w #[]).toList := (hF.dnF_iff v hv_lt w).mpr ⟨hw_lt, hw⟩
        have hm : v ∈ (F.dnF.getD w #[]).toList.filter (fun z => inReg.getD z false) :=
          List.mem_filter.mpr ⟨hv_dn, hv_inReg⟩
        exact List.length_pos_of_mem hm)
      (fun w hw => (hwk_iff w).mp (by rw [hwk_tl]; exact List.mem_append_left _ hw) |>.2.2)
    dsimp only at hfor
    obtain ⟨⟨cnt', work'⟩, c', hfor_eq⟩ : ∃ x y,
        (forL (F.upF.getD v #[]).toList (cnt, work.pop) (hmAdvDec e)).run (c + 4) = (x, y) := ⟨⟨_, _⟩, _, rfl⟩
    rw [hfor_eq] at hfor; dsimp only at hfor
    obtain ⟨hcnt'_sz, hc', hcnt'_get, hwk'_nd, hwk'_mem⟩ := hfor
    have hstep : (hmAdvBody F e (cnt, work, inReg)).run (c + 1) = (some (cnt', work', inReg'), c') := by
      have hc4 : c + 1 + 1 + 1 + 1 = c + 4 := by omega
      simp only [hmAdvBody, run_bind, run_pop, hb, run_wr, run_rd, hc4, hfor_eq, run_pure, inReg']
    rw [hstep]
    have hP_ins_sub : insert vf Popped ⊆ Drop := Finset.insert_subset hv_drop hPsub
    have hP_card_lt : Popped.card < Drop.card := by
      have := Finset.card_le_card hP_ins_sub
      rw [Finset.card_insert_of_notMem hv_not_P] at this; omega
    have hcnt'_old : ∀ w : Fin F.M, w ∈ oldReg →
        cnt'.getD w.val 0 = ((F.dnF.getD w.val #[]).toList.filter (fun u => inReg'.getD u false)).length := by
      intro w hw_old
      rw [hcnt'_get w.val, hcnt_old w hw_old]
      have hmem_iff : w.val ∈ (F.upF.getD v #[]).toList ↔ v ∈ (F.dnF.getD w.val #[]).toList := by
        rw [hF.dnF_iff v hv_lt w.val]; exact ⟨fun h => ⟨w.isLt, h⟩, fun h => h.2⟩
      have hfilt_eq : (F.dnF.getD w.val #[]).toList.filter (fun u => inReg'.getD u false) =
          (F.dnF.getD w.val #[]).toList.filter (fun u => inReg.getD u false && decide (u ≠ v)) := by
        apply List.filter_congr
        intro u hu_dn
        rw [getD_setIfInBounds]
        by_cases huv : u = v
        · subst huv; simp [hirsz, hv_lt]
        · simp [huv]
      rw [hfilt_eq, filter_length_sdiff_insert _ _ v (hF.dnF_nodup w.val w.isLt) hv_inReg]
      by_cases hm : v ∈ (F.dnF.getD w.val #[]).toList
      · rw [if_pos (hmem_iff.mpr hm), if_pos hm]
      · rw [if_neg (fun h => hm (hmem_iff.mp h)), if_neg hm]
    refine ⟨Drop.card - (insert vf Popped).card, by rw [Finset.card_insert_of_notMem hv_not_P]; omega,
      insert vf Popped, hP_ins_sub, rfl, hcnt'_sz, by simp [inReg', hirsz], hwk'_nd, ?_, hir'_get, ?_,
      hcnt'_old, ?_, ?_⟩
    · intro u hu huo
      rw [hcnt'_get u, if_neg (fun hm => by
        have hmo := (hup_oldReg vf hv_old u hm).2
        rw [holdReg_def] at hmo; exact huo (Finset.mem_filter.mp hmo).2.1)]
      have := hcnt_oth u hu huo; omega
    · intro x hx u hu_dn hu_reg
      rcases Finset.mem_insert.mp hx with rfl | hxP
      · have hu_lt : u < F.M := hF.dnF_lt v hv_lt u hu_dn
        have hlen0 : ((F.dnF.getD v #[]).toList.filter (fun z => inReg.getD z false)).length = 0 := by
          rw [← hcnt_old vf hv_old]; exact hv_cnt0
        have hu_f : inReg.getD u false = false := by
          by_contra hnt
          have ht : inReg.getD u false = true := by
            cases h : inReg.getD u false
            · exact absurd h hnt
            · rfl
          have hm : u ∈ (F.dnF.getD v #[]).toList.filter (fun z => inReg.getD z false) :=
            List.mem_filter.mpr ⟨hu_dn, ht⟩
          have := List.length_pos_of_mem hm; omega
        rw [hir_get u hu_lt] at hu_f
        by_contra hnot
        have hnotP : ¬ (∃ hu : u < F.M, ⟨u, hu⟩ ∈ Popped) := fun ⟨_, hP⟩ => hnot ⟨hu_lt, Finset.mem_insert_of_mem hP⟩
        rw [if_neg hnotP, hu_reg] at hu_f; cases hu_f
      · obtain ⟨hu_lt, huP⟩ := hPop_cl x hxP u hu_dn hu_reg
        exact ⟨hu_lt, Finset.mem_insert_of_mem huP⟩
    · intro w
      rw [hwk'_mem w]
      constructor
      · rintro (hw_pop | ⟨hw_up, hw_ne, hcnt_1⟩)
        · have hw_wk : w ∈ work.toList := by rw [hwk_tl]; exact List.mem_append_left _ hw_pop
          obtain ⟨hw_lt, hw_dp, hcnt_0⟩ := (hwk_iff w).mp hw_wk
          have hw_ne_v : w ≠ v := fun h => hv_not_pop (h ▸ hw_pop)
          have hw_not_up : w ∉ (F.upF.getD v #[]).toList := by
            intro hup
            have hv_dn : v ∈ (F.dnF.getD w #[]).toList := (hF.dnF_iff v hv_lt w).mpr ⟨hw_lt, hup⟩
            have hwd := (Finset.mem_sdiff.mp hw_dp).1
            rw [hDrop_def] at hwd
            have hco := hcnt_old ⟨w, hw_lt⟩ (Finset.mem_filter.mp hwd).1
            have hm : v ∈ (F.dnF.getD w #[]).toList.filter (fun u => inReg.getD u false) :=
              List.mem_filter.mpr ⟨hv_dn, hv_inReg⟩
            have hpos := List.length_pos_of_mem hm
            have hco' : cnt.getD w 0 = ((F.dnF.getD w #[]).toList.filter (fun u => inReg.getD u false)).length := hco
            have h0 : cnt.getD w 0 = 0 := hcnt_0
            omega
          refine ⟨hw_lt, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw_dp).1, fun hm => ?_⟩,
            by rw [hcnt'_get w, if_neg hw_not_up, hcnt_0]⟩
          rcases Finset.mem_insert.mp hm with heq | hP
          · exact hw_ne_v (congrArg Fin.val heq)
          · exact (Finset.mem_sdiff.mp hw_dp).2 hP
        · obtain ⟨hw_lt, hw_old⟩ := hup_oldReg vf hv_old w hw_up
          have hcnt'_0 : cnt'.getD w 0 = 0 := by rw [hcnt'_get w, if_pos hw_up, hcnt_1]
          have hw_not_P' : (⟨w, hw_lt⟩ : Fin F.M) ∉ insert vf Popped := by
            intro hm
            rcases Finset.mem_insert.mp hm with heq | hP
            · have : w = v := congrArg Fin.val heq
              subst this
              obtain ⟨_, _, hcov⟩ := (upF_mem_iff hI hF hv_lt w).mp hw_up
              exact (H.isStrictOrder _).irrefl _ hcov.1
            · have hv_dn : v ∈ (F.dnF.getD w #[]).toList := (hF.dnF_iff v hv_lt w).mpr ⟨hw_lt, hw_up⟩
              obtain ⟨_, hvP⟩ := hPop_cl ⟨w, hw_lt⟩ hP v hv_dn hv_reg
              exact hv_not_P hvP
          have hw_not_Keep : (⟨w, hw_lt⟩ : Fin F.M) ∉ Keep := by
            intro hwK
            obtain ⟨u, hu_dn, hu_ek⟩ := hkeep_pred ⟨w, hw_lt⟩ hwK
            have hu_not_P' : u ∉ insert vf Popped := by
              intro hm
              have huD : u ∈ Drop := hP_ins_sub hm
              rcases hu_ek with heq | huK
              · exact he_not_Drop ((Fin.ext heq : u = ⟨e, he_lt⟩) ▸ huD)
              · rw [hDrop_def] at huD; rw [hKeep_def] at huK
                exact (Finset.mem_filter.mp huD).2.2 (Finset.mem_filter.mp huK).2
            have hu_reg : S_inReg.getD u.val false = true := by
              rcases hu_ek with heq | huK
              · rw [heq]; exact he_reg
              · rw [hKeep_def] at huK
                have huo := (Finset.mem_filter.mp huK).1
                rw [holdReg_def] at huo; exact (Finset.mem_filter.mp huo).2.2
            have hu_ir' : inReg'.getD u.val false = true := by
              rw [hir'_get u.val u.isLt]
              have hnot : ¬ (∃ hu : u.val < F.M, ⟨u.val, hu⟩ ∈ insert vf Popped) := fun ⟨_, h⟩ => hu_not_P' h
              rw [if_neg hnot]; exact hu_reg
            have hco := hcnt'_old ⟨w, hw_lt⟩ hw_old
            have hm : u.val ∈ (F.dnF.getD w #[]).toList.filter (fun z => inReg'.getD z false) :=
              List.mem_filter.mpr ⟨hu_dn, hu_ir'⟩
            have := List.length_pos_of_mem hm
            dsimp only at hco; omega
          refine ⟨hw_lt, Finset.mem_sdiff.mpr ⟨?_, hw_not_P'⟩, hcnt'_0⟩
          rw [hDrop_def]
          exact Finset.mem_filter.mpr ⟨hw_old, hw_ne, fun hlt =>
            hw_not_Keep (by rw [hKeep_def]; exact Finset.mem_filter.mpr ⟨hw_old, hlt⟩)⟩
      · rintro ⟨hw_lt, hw_dp', hcnt'_0⟩
        have hw_drop : (⟨w, hw_lt⟩ : Fin F.M) ∈ Drop := (Finset.mem_sdiff.mp hw_dp').1
        have hw_not_P' : (⟨w, hw_lt⟩ : Fin F.M) ∉ insert vf Popped := (Finset.mem_sdiff.mp hw_dp').2
        have hw_ne_v : w ≠ v := fun h => hw_not_P' (Finset.mem_insert_self vf Popped |> fun hm => by
          have : (⟨w, hw_lt⟩ : Fin F.M) = vf := Fin.ext h; rwa [this])
        have hw_not_P : (⟨w, hw_lt⟩ : Fin F.M) ∉ Popped := fun hP => hw_not_P' (Finset.mem_insert_of_mem hP)
        have hw_drop' := hw_drop; rw [hDrop_def] at hw_drop'
        by_cases hw_up : w ∈ (F.upF.getD v #[]).toList
        · right
          have hcnt_pos : 0 < cnt.getD w 0 := by
            rw [hcnt_old ⟨w, hw_lt⟩ (Finset.mem_filter.mp hw_drop').1]
            have hm : v ∈ (F.dnF.getD w #[]).toList.filter (fun u => inReg.getD u false) :=
              List.mem_filter.mpr ⟨(hF.dnF_iff v hv_lt w).mpr ⟨hw_lt, hw_up⟩, hv_inReg⟩
            exact List.length_pos_of_mem hm
          rw [hcnt'_get w, if_pos hw_up] at hcnt'_0
          exact ⟨hw_up, (Finset.mem_filter.mp hw_drop').2.1, by omega⟩
        · left
          rw [hcnt'_get w, if_neg hw_up] at hcnt'_0
          have hw_wk : w ∈ work.toList :=
            (hwk_iff w).mpr ⟨hw_lt, Finset.mem_sdiff.mpr ⟨hw_drop, hw_not_P⟩, by omega⟩
          rw [hwk_tl, List.mem_append, List.mem_singleton] at hw_wk
          exact hw_wk.resolve_right hw_ne_v
    · rw [Finset.card_insert_of_notMem hv_not_P, Finset.sum_insert hv_not_P]
      have hlen : (F.upF.getD v #[]).toList.length = (F.upF.getD v #[]).size := Array.length_toList
      have hvf : (F.upF.getD vf.val #[]).size = (F.upF.getD v #[]).size := rfl
      omega

private lemma hmAdvance_spec_aux {n : ℕ} (H H' : Market (Fin n)) (I : HassePres n) (p : Fin n)
    (X : Equiv.Perm (Fin n)) (F : Flat) (fuel : ℕ)
    (s : HMState (Qset H' X p)) (S : HMSt)
    (a : Fin n) (y_old : Tilde (Qset H' X p)) (e c0 : ℕ)
    (hI : Represents I H) (hF : ValidFlat H I F) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (hs : HMReachable H' X p (Qset H' X p) s)
    (hfuel : F.M < fuel)
    (hcnt_sz : S.cnt.size = F.M) (hir_sz : S.inReg.size = F.M) (hrn_sz : S.rootN.size = n)
    (ha_al : Sum.inl a ∉ s.R) (hYa_old : s.Y (.inl a) = some y_old)
    (hroot_cases :
      (S.rootN.getD a.val none = none ∧ tildeIota p y_old = p ∧
        (S.vroot.getD a.val #[]).toList.Nodup ∧
        (∀ v ∈ (S.vroot.getD a.val #[]).toList,
          v < F.M ∧ F.own.getD v 0 = a.val ∧ S.inReg.getD v false = true)) ∨
      (∃ r < F.M, S.rootN.getD a.val none = some r ∧
        F.own.getD r 0 = a.val ∧ F.gid.getD r 0 = (tildeIota p y_old).val ∧
        S.inReg.getD r false = false ∧ (a ≠ p → tildeIota p y_old ≠ p)))
    (hreg_iff : ∀ v < F.M, F.own.getD v 0 = a.val →
      ∀ b : Fin n, F.gid.getD v 0 = b.val →
        (S.inReg.getD v false = true ↔ H'.lt a (tildeIota p y_old) b))
    (hcnt_all : ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
      let outs0 := match S.rootN.getD a.val none with
        | none => S.vroot.getD a.val #[]
        | some r => F.upF.getD r #[]
      S.cnt.getD v 0 =
        (if v ∈ outs0.toList then 1 else 0) +
        ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length ∧
      0 < S.cnt.getD v 0)
    (he_lt : e < F.M) (he_own : F.own.getD e 0 = a.val) (he_reg : S.inReg.getD e false = true) :
    let res := (hmAdvance F fuel S a.val e).run c0
    let S' := res.1
    let alive (T : HMSt) : ℕ :=
      (Finset.univ.filter (fun v : Fin F.M => T.inReg.getD v.val false = true)).card
    let unR (T : HMSt) : ℕ :=
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => (T.rootN.getD b.val none).isNone),
        (T.vroot.getD b.val #[]).size
    let unS (T : HMSt) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
          T.inReg.getD v.val false = true ∨
          T.rootN.getD (F.own.getD v.val 0) none = some v.val),
        (F.upF.getD v.val #[]).size
    S'.inQ = S.inQ ∧ S'.Y = S.Y ∧ S'.Yin = S.Yin ∧ S'.R = S.R ∧
    S'.vroot = S.vroot ∧ S'.inL = S.inL ∧ S'.inP = S.inP ∧
    S'.active = S.active ∧ S'.blocked = S.blocked ∧
    S'.cnt.size = F.M ∧ S'.inReg.size = F.M ∧ S'.rootN.size = n ∧
    (∀ b < n, b ≠ a.val → S'.rootN.getD b none = S.rootN.getD b none) ∧
    S'.rootN.getD a.val none = some e ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val →
      S'.inReg.getD v false = S.inReg.getD v false ∧ S'.cnt.getD v 0 = S.cnt.getD v 0) ∧
    (∀ v < F.M, F.own.getD v 0 = a.val →
      ∀ be b : Fin n, F.gid.getD e 0 = be.val → F.gid.getD v 0 = b.val →
        (S'.inReg.getD v false = true ↔ H'.lt a be b)) ∧
    (∀ v < F.M, F.own.getD v 0 = a.val → S'.inReg.getD v false = true →
      S'.cnt.getD v 0 =
        (if v ∈ (F.upF.getD e #[]).toList then 1 else 0) +
        ((F.dnF.getD v #[]).toList.filter (fun u => S'.inReg.getD u false)).length ∧
      0 < S'.cnt.getD v 0) ∧
    (∀ v < F.M, S'.inReg.getD v false = true → S.inReg.getD v false = true) ∧
    S'.inReg.getD e false = false ∧
    alive S' < alive S ∧
    res.2 + 5 * unR S' + 5 * unS S' + 4 * alive S' ≤
      c0 + 6 + 5 * unR S + 5 * unS S + 4 * alive S := by
  classical
  set be : Fin n := ⟨F.gid.getD e 0, node_gid_lt hF he_lt⟩
  have he_lt_old : H'.lt a (tildeIota p y_old) be :=
    (hreg_iff e he_lt he_own be rfl).mp he_reg
  have hbe_ne_p : a ≠ p → be ≠ p := fun hap hbp =>
    not_lt_p_of_Y hX hH hs a hap ha_al y_old hYa_old (hbp ▸ he_lt_old)
  have hreg_ne_p : ∀ (v : ℕ) (hv : v < F.M), F.own.getD v 0 = a.val → S.inReg.getD v false = true →
      a ≠ p → (⟨F.gid.getD v 0, node_gid_lt hF hv⟩ : Fin n) ≠ p := fun v hv hvo hvr hap hvp =>
    not_lt_p_of_Y hX hH hs a hap ha_al y_old hYa_old
      (hvp ▸ (hreg_iff v hv hvo ⟨F.gid.getD v 0, node_gid_lt hF hv⟩ rfl).mp hvr)
  have hlt_agree : ∀ v (hv : v < F.M), F.own.getD v 0 = a.val →
      (S.inReg.getD v false = true →
        (H'.lt a be ⟨F.gid.getD v 0, node_gid_lt hF hv⟩ ↔ H.lt a be ⟨F.gid.getD v 0, node_gid_lt hF hv⟩)) := by
    intro v hv hvo hvr
    by_cases hap : a = p
    · subst hap; rw [(imp_props hH).1]
    · exact (imp_props hH).2.1 a be _ (hbe_ne_p hap) (hreg_ne_p v hv hvo hvr hap)
  have hkeep_in_reg : ∀ v (hv : v < F.M), F.own.getD v 0 = a.val →
      H'.lt a be ⟨F.gid.getD v 0, node_gid_lt hF hv⟩ → S.inReg.getD v false = true := by
    intro v hv hvo hlt
    exact (hreg_iff v hv hvo _ rfl).mpr ((H'.isStrictOrder a).trans _ _ _ he_lt_old hlt)
  let oldReg : Finset (Fin F.M) :=
    Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val ∧ S.inReg.getD v.val false = true)
  let Keep : Finset (Fin F.M) :=
    oldReg.filter (fun v : Fin F.M => H.lt a be ⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩)
  let Drop : Finset (Fin F.M) :=
    oldReg.filter (fun v : Fin F.M => v.val ≠ e ∧ ¬ H.lt a be ⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩)
  have he_oldReg : (⟨e, he_lt⟩ : Fin F.M) ∈ oldReg :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_own, he_reg⟩
  have he_not_Keep : (⟨e, he_lt⟩ : Fin F.M) ∉ Keep := by
    intro h; rw [Finset.mem_filter] at h; exact (H.isStrictOrder a).irrefl be h.2
  have he_not_Drop : (⟨e, he_lt⟩ : Fin F.M) ∉ Drop := by
    intro h; rw [Finset.mem_filter] at h; exact h.2.1 rfl
  have hkeep_pred : ∀ w ∈ Keep, ∃ u : Fin F.M,
      u.val ∈ (F.dnF.getD w.val #[]).toList ∧ (u.val = e ∨ u ∈ Keep) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hw_old, hlt_ew⟩ := hw
    rw [Finset.mem_filter] at hw_old
    obtain ⟨_, hw_own, _⟩ := hw_old
    obtain ⟨d, hd_ge, hcov⟩ := exists_cover_up H a be ⟨F.gid.getD w.val 0, node_gid_lt hF w.isLt⟩ hlt_ew
    have hd_acc : H.Acceptable a d := by
      rcases hd_ge with rfl | hlt_ed
      · have hacc := node_acc hI hF he_lt
        have h1 : (⟨F.own.getD e 0, node_own_lt hF he_lt⟩ : Fin n) = a := Fin.ext he_own
        rwa [h1] at hacc
      · intro hda
        have hacc := node_acc hI hF he_lt
        have h1 : (⟨F.own.getD e 0, node_own_lt hF he_lt⟩ : Fin n) = a := Fin.ext he_own
        rw [h1] at hacc
        exact hacc ((H.isStrictOrder a).trans _ _ _ hlt_ed hda)
    obtain ⟨u, hu_lt, hu_own, hu_gid⟩ := exists_node_of_acc hI hF a d hd_acc
    have hu_dn : u ∈ (F.dnF.getD w.val #[]).toList := by
      rw [dnF_mem_iff hI hF w.isLt u]
      refine ⟨hu_lt, by rw [hu_own, hw_own], ?_⟩
      have h1 : (⟨F.own.getD w.val 0, node_own_lt hF w.isLt⟩ : Fin n) = a := Fin.ext hw_own
      have h2 : (⟨F.gid.getD u 0, node_gid_lt hF hu_lt⟩ : Fin n) = d := Fin.ext hu_gid
      rw [h1, h2]; exact hcov
    refine ⟨⟨u, hu_lt⟩, hu_dn, ?_⟩
    rcases hd_ge with rfl | hlt_ed
    · left; exact node_inj hI hF hu_lt he_lt (by rw [hu_own, he_own]) hu_gid
    · right
      have hd_ne_p : a ≠ p → d ≠ p := by
        intro hap hdp
        have hlt_ep : H'.lt a be p := (imp_props hH).2.2.1 a be (hdp ▸ hlt_ed)
        exact not_lt_p_of_Y hX hH hs a hap ha_al y_old hYa_old
          ((H'.isStrictOrder a).trans _ _ _ he_lt_old hlt_ep)
      have hlt_ed' : H'.lt a be d := by
        by_cases hap : a = p
        · subst hap; rwa [(imp_props hH).1]
        · exact ((imp_props hH).2.1 a be d (hbe_ne_p hap) (hd_ne_p hap)).mpr hlt_ed
      have hu_reg : S.inReg.getD u false = true :=
        (hreg_iff u hu_lt hu_own d hu_gid).mpr ((H'.isStrictOrder a).trans _ _ _ he_lt_old hlt_ed')
      have h2 : (⟨F.gid.getD u 0, node_gid_lt hF hu_lt⟩ : Fin n) = d := Fin.ext hu_gid
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_own, hu_reg⟩, h2 ▸ hlt_ed⟩
  let outs0 : Array ℕ := match S.rootN.getD a.val none with
    | none => S.vroot.getD a.val #[]
    | some r => F.upF.getD r #[]
  have houts0_nd : outs0.toList.Nodup := by
    simp only [outs0]
    rcases hroot_cases with ⟨hr, _, hnd, _⟩ | ⟨r, hr_lt, hr, _, _, _, _⟩
    · rw [hr]; exact hnd
    · rw [hr]; exact hF.upF_nodup r hr_lt
  have houts0_mem_oldReg : ∀ w ∈ outs0.toList, ∃ hw : w < F.M, ⟨w, hw⟩ ∈ oldReg := by
    intro w hw
    simp only [outs0] at hw
    rcases hroot_cases with ⟨hr, _, _, hsub⟩ | ⟨r, hr_lt, hr, hr_own, hr_gid, _, hy_ne_p⟩
    · rw [hr] at hw
      obtain ⟨h1, h2, h3⟩ := hsub w hw
      exact ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h3⟩⟩
    · rw [hr] at hw
      obtain ⟨hw_lt, hw_own, hcov⟩ := (upF_mem_iff hI hF hr_lt w).mp hw
      have hown_a : F.own.getD w 0 = a.val := hw_own.trans hr_own
      have h1 : (⟨F.own.getD r 0, node_own_lt hF hr_lt⟩ : Fin n) = a := Fin.ext hr_own
      have h2 : (⟨F.gid.getD r 0, node_gid_lt hF hr_lt⟩ : Fin n) = tildeIota p y_old := Fin.ext hr_gid
      rw [h1, h2] at hcov
      have hlt_H : H.lt a (tildeIota p y_old) ⟨F.gid.getD w 0, node_gid_lt hF hw_lt⟩ := hcov.1
      have hlt_H' : H'.lt a (tildeIota p y_old) ⟨F.gid.getD w 0, node_gid_lt hF hw_lt⟩ := by
        by_cases hap : a = p
        · subst hap; rwa [(imp_props hH).1]
        · have hbw_ne_p : (⟨F.gid.getD w 0, node_gid_lt hF hw_lt⟩ : Fin n) ≠ p := fun hwp =>
            not_lt_p_of_Y hX hH hs a hap ha_al y_old hYa_old
              ((imp_props hH).2.2.1 a _ (hwp ▸ hlt_H))
          exact ((imp_props hH).2.1 a _ _ (hy_ne_p hap) hbw_ne_p).mpr hlt_H
      exact ⟨hw_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hown_a,
        (hreg_iff w hw_lt hown_a _ rfl).mpr hlt_H'⟩⟩
  have hup_oldReg : ∀ v ∈ oldReg, ∀ w ∈ (F.upF.getD v.val #[]).toList,
      ∃ hw : w < F.M, ⟨w, hw⟩ ∈ oldReg := by
    intro v hv w hw
    rw [Finset.mem_filter] at hv
    obtain ⟨_, hv_own, hv_reg⟩ := hv
    obtain ⟨hw_lt, hw_own, hcov⟩ := (upF_mem_iff hI hF v.isLt w).mp hw
    have hown_a : F.own.getD w 0 = a.val := hw_own.trans hv_own
    have h1 : (⟨F.own.getD v.val 0, node_own_lt hF v.isLt⟩ : Fin n) = a := Fin.ext hv_own
    rw [h1] at hcov
    have hlt_old_v : H'.lt a (tildeIota p y_old) ⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩ :=
      (hreg_iff v.val v.isLt hv_own _ rfl).mp hv_reg
    have hlt_vw' : H'.lt a ⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩
        ⟨F.gid.getD w 0, node_gid_lt hF hw_lt⟩ := by
      by_cases hap : a = p
      · subst hap; rw [(imp_props hH).1]; exact hcov.1
      · have hbv_ne : (⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩ : Fin n) ≠ p :=
          hreg_ne_p v.val v.isLt hv_own hv_reg hap
        have hbw_ne : (⟨F.gid.getD w 0, node_gid_lt hF hw_lt⟩ : Fin n) ≠ p := fun hwp =>
          not_lt_p_of_Y hX hH hs a hap ha_al y_old hYa_old
            ((H'.isStrictOrder a).trans _ _ _ hlt_old_v ((imp_props hH).2.2.1 a _ (hwp ▸ hcov.1)))
        exact ((imp_props hH).2.1 a _ _ hbv_ne hbw_ne).mpr hcov.1
    exact ⟨hw_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hown_a,
      (hreg_iff w hw_lt hown_a _ rfl).mpr ((H'.isStrictOrder a).trans _ _ _ hlt_old_v hlt_vw')⟩⟩
  have hp1 := hmAdvDec_forL_spec (M := F.M) e outs0.toList S.cnt #[] (c0 + 2)
    houts0_nd (fun w hw => (houts0_mem_oldReg w hw).1) hcnt_sz (by simp)
    (fun w hw => by
      obtain ⟨hw_lt, hw_old⟩ := houts0_mem_oldReg w hw
      rw [Finset.mem_filter] at hw_old
      exact (hcnt_all w hw_lt hw_old.2.1 hw_old.2.2).2)
    (fun _ h => by simp at h)
  dsimp only at hp1
  obtain ⟨⟨cnt1, work1⟩, c1, hp1_eq⟩ : ∃ x y,
      (forL outs0.toList (S.cnt, #[]) (hmAdvDec e)).run (c0 + 2) = (x, y) := ⟨⟨_, _⟩, _, rfl⟩
  rw [hp1_eq] at hp1; dsimp only at hp1
  obtain ⟨hcnt1_sz, hc1, hcnt1_get, hwk1_nd, hwk1_mem⟩ := hp1
  have hcnt1_oldReg : ∀ v : Fin F.M, v ∈ oldReg →
      cnt1.getD v.val 0 = ((F.dnF.getD v.val #[]).toList.filter (fun u => S.inReg.getD u false)).length := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have hsp := (hcnt_all v.val v.isLt hv.2.1 hv.2.2).1
    rw [hcnt1_get v.val, hsp]
    change ((if v.val ∈ outs0.toList then 1 else 0) +
      ((F.dnF.getD v.val #[]).toList.filter (fun u => S.inReg.getD u false)).length) -
      (if v.val ∈ outs0.toList then 1 else 0) = _
    omega
  have hcnt1_keep_pos : ∀ w ∈ Keep,
      0 < ((F.dnF.getD w.val #[]).toList.filter (fun u => S.inReg.getD u false)).length := by
    intro w hw
    obtain ⟨u, hu_dn, hu_ek⟩ := hkeep_pred w hw
    have hu_reg : S.inReg.getD u.val false = true := by
      rcases hu_ek with heq | huK
      · rw [heq]; exact he_reg
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp huK).1).2.2
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hu_dn, hu_reg⟩)
  have hwk1_iff : ∀ w, w ∈ work1.toList ↔ ∃ hw : w < F.M, ⟨w, hw⟩ ∈ Drop ∧ cnt1.getD w 0 = 0 := by
    intro w
    rw [hwk1_mem w]
    simp only [Array.toList_empty, List.not_mem_nil, false_or]
    constructor
    · rintro ⟨hw_outs, hw_ne, hcnt_eq1⟩
      obtain ⟨hw_lt, hw_old⟩ := houts0_mem_oldReg w hw_outs
      have hcnt1_0 : cnt1.getD w 0 = 0 := by rw [hcnt1_get w, if_pos hw_outs, hcnt_eq1]
      have hw_not_Keep : (⟨w, hw_lt⟩ : Fin F.M) ∉ Keep := by
        intro hwK
        have h1 := hcnt1_keep_pos ⟨w, hw_lt⟩ hwK
        have h2 := hcnt1_oldReg ⟨w, hw_lt⟩ hw_old
        dsimp only at h1 h2
        omega
      refine ⟨hw_lt, Finset.mem_filter.mpr ⟨hw_old, hw_ne, fun hlt =>
        hw_not_Keep (Finset.mem_filter.mpr ⟨hw_old, hlt⟩)⟩, hcnt1_0⟩
    · rintro ⟨hw_lt, hw_drop, hcnt1_0⟩
      rw [Finset.mem_filter] at hw_drop
      obtain ⟨hw_old, hw_ne, _⟩ := hw_drop
      have hv_old' := Finset.mem_filter.mp hw_old
      have ⟨hsp, hpos⟩ := hcnt_all w hw_lt hv_old'.2.1 hv_old'.2.2
      have hlen0 : ((F.dnF.getD w #[]).toList.filter (fun u => S.inReg.getD u false)).length = 0 := by
        rw [← hcnt1_oldReg ⟨w, hw_lt⟩ hw_old]; exact hcnt1_0
      have hw_outs : w ∈ outs0.toList := by
        by_contra hno
        change S.cnt.getD w 0 = (if w ∈ outs0.toList then 1 else 0) + _ at hsp
        rw [if_neg hno, hlen0] at hsp; omega
      refine ⟨hw_outs, hw_ne, ?_⟩
      change S.cnt.getD w 0 = (if w ∈ outs0.toList then 1 else 0) + _ at hsp
      rw [if_pos hw_outs, hlen0] at hsp; omega
  have hW := hmAdvWhile_spec hI hF a e he_lt be rfl S.cnt S.inReg he_reg hir_sz oldReg Keep Drop
    rfl rfl rfl he_not_Drop hkeep_pred hup_oldReg cnt1 work1 c1 fuel hfuel hcnt1_sz hwk1_nd
    (fun v hv hvo => by
      rw [hcnt1_get v, if_neg (fun hm => hvo (Finset.mem_filter.mp (houts0_mem_oldReg v hm).2).2.1)]; omega)
    hcnt1_oldReg hwk1_iff
  dsimp only at hW
  obtain ⟨⟨cnt2, work2, inReg2⟩, c2, hW_eq⟩ : ∃ x y,
      (whileF fuel (cnt1, work1, S.inReg) (hmAdvBody F e)).run c1 = (x, y) := ⟨⟨_, _, _⟩, _, rfl⟩
  rw [hW_eq] at hW; dsimp only at hW
  obtain ⟨hcnt2_sz, hir2_sz, hcnt2_oth, hir2_get, hcnt2_old, hc2⟩ := hW
  let inReg3 := inReg2.setIfInBounds e false
  let rootN3 := S.rootN.setIfInBounds a.val (some e)
  let S' : HMSt := { S with cnt := cnt2, inReg := inReg3, rootN := rootN3 }
  have hfull : (hmAdvance F fuel S a.val e).run c0 = (S', c2 + 2) := by
    have houts_cont : ∀ {β : Type} (k : Array ℕ → Prog β),
        (match S.rootN.getD a.val none with
          | none => rd S.vroot a.val #[] >>= k
          | some v => rd F.upF v #[] >>= k).run (c0 + 1) = (k outs0).run (c0 + 2) := by
      intro β k
      simp only [outs0]
      cases S.rootN.getD a.val none <;> rw [run_bind, run_rd]
    rw [hmAdvance, run_bind, run_rd]; dsimp only
    erw [houts_cont]
    rw [run_bind]; erw [hp1_eq]; dsimp only
    rw [run_bind]; erw [hW_eq]; dsimp only
    rw [run_bind, run_wr]; dsimp only
    rw [run_bind, run_wr]; dsimp only
    rw [run_pure]
  rw [hfull]; dsimp only
  have hir3_get : ∀ v < F.M, inReg3.getD v false =
      if (∃ hv : v < F.M, ⟨v, hv⟩ ∈ insert ⟨e, he_lt⟩ Drop) then false else S.inReg.getD v false := by
    intro v hv
    rw [getD_setIfInBounds]
    by_cases hve : v = e
    · subst hve; simp [hir2_sz, he_lt]
    · have hne : (⟨v, hv⟩ : Fin F.M) ≠ ⟨e, he_lt⟩ := fun h => hve (congrArg Fin.val h)
      simp only [hve, false_and, ↓reduceIte, hir2_get v hv, Finset.mem_insert, hne, false_or]
  have hir3_iff_keep : ∀ v (hv : v < F.M), F.own.getD v 0 = a.val →
      (inReg3.getD v false = true ↔ (⟨v, hv⟩ : Fin F.M) ∈ Keep) := by
    intro v hv hvo
    rw [hir3_get v hv]
    constructor
    · intro ht
      have hnot : (⟨v, hv⟩ : Fin F.M) ∉ insert ⟨e, he_lt⟩ Drop := by
        intro hm; simp [hv, hm] at ht
      have hreg : S.inReg.getD v false = true := by simpa [hv, hnot] using ht
      have hv_old : (⟨v, hv⟩ : Fin F.M) ∈ oldReg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvo, hreg⟩
      have hv_ne : v ≠ e := fun h => hnot (Finset.mem_insert_self _ _ |> fun hm => by
        have : (⟨v, hv⟩ : Fin F.M) = ⟨e, he_lt⟩ := Fin.ext h; rwa [this])
      by_contra hnk
      have hnot_lt : ¬ H.lt a be ⟨F.gid.getD v 0, node_gid_lt hF hv⟩ := fun h =>
        hnk (Finset.mem_filter.mpr ⟨hv_old, h⟩)
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv_old, hv_ne, hnot_lt⟩))
    · intro hvK
      have hv_old : (⟨v, hv⟩ : Fin F.M) ∈ oldReg := (Finset.mem_filter.mp hvK).1
      have hreg : S.inReg.getD v false = true := (Finset.mem_filter.mp hv_old).2.2
      have hnot : (⟨v, hv⟩ : Fin F.M) ∉ insert ⟨e, he_lt⟩ Drop := by
        intro hm
        rcases Finset.mem_insert.mp hm with heq | hD
        · exact he_not_Keep (heq ▸ hvK)
        · exact (Finset.mem_filter.mp hD).2.2 (Finset.mem_filter.mp hvK).2
      simp [hv, hnot, hreg]
  let alive (T : HMSt) : ℕ :=
    (Finset.univ.filter (fun v : Fin F.M => T.inReg.getD v.val false = true)).card
  let unR (T : HMSt) : ℕ :=
    ∑ b ∈ Finset.univ.filter (fun b : Fin n => (T.rootN.getD b.val none).isNone),
      (T.vroot.getD b.val #[]).size
  let unS (T : HMSt) : ℕ :=
    ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
        T.inReg.getD v.val false = true ∨
        T.rootN.getD (F.own.getD v.val 0) none = some v.val),
      (F.upF.getD v.val #[]).size
  have halive_eq : alive S' + (1 + Drop.card) = alive S := by
    have hdisj : Disjoint (Finset.univ.filter (fun v : Fin F.M => S'.inReg.getD v.val false = true))
        (insert ⟨e, he_lt⟩ Drop) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_filter] at hv1
      have := hir3_get v.val v.isLt
      change S'.inReg.getD v.val false = _ at this
      rw [this] at hv1; simp [v.isLt, hv2] at hv1
    have hunion : Finset.univ.filter (fun v : Fin F.M => S'.inReg.getD v.val false = true) ∪
        insert ⟨e, he_lt⟩ Drop =
        Finset.univ.filter (fun v : Fin F.M => S.inReg.getD v.val false = true) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have h3 := hir3_get v.val v.isLt
      change S'.inReg.getD v.val false = _ at h3
      rw [h3]
      by_cases hm : v ∈ insert ⟨e, he_lt⟩ Drop
      · simp only [v.isLt, hm, exists_const, ↓reduceIte, Bool.false_eq_true, or_true, true_iff]
        rcases Finset.mem_insert.mp hm with rfl | hD
        · exact he_reg
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2.2
      · simp [v.isLt, hm]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_insert_of_notMem he_not_Drop] at hcard
    dsimp only [alive]; omega
  have hpot : 5 * unR S' + 5 * unS S' + 5 * outs0.size +
      5 * ∑ v ∈ Drop, (F.upF.getD v.val #[]).size ≤
      5 * unR S + 5 * unS S := by
    have hroot_other : ∀ b : Fin n, b ≠ a → S'.rootN.getD b.val none = S.rootN.getD b.val none := by
      intro b hba
      change rootN3.getD b.val none = _
      rw [getD_setIfInBounds]; simp [Fin.val_ne_of_ne hba]
    have hroot_a : S'.rootN.getD a.val none = some e := by
      change rootN3.getD a.val none = _
      rw [getD_setIfInBounds]; simp [hrn_sz, a.isLt]
    rcases hroot_cases with ⟨hr, _, _, _⟩ | ⟨r, hr_lt, hr, hr_own, _, hr_nreg, _⟩
    · have hunR : unR S' + outs0.size = unR S := by
        dsimp only [unR]
        have hsub : Finset.univ.filter (fun b : Fin n => (S.rootN.getD b.val none).isNone) =
            insert a (Finset.univ.filter (fun b : Fin n => (S'.rootN.getD b.val none).isNone)) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hba : b = a
          · subst hba; simp [hr, hroot_a]
          · simp [hba, hroot_other b hba]
        have ha_not : a ∉ Finset.univ.filter (fun b : Fin n => (S'.rootN.getD b.val none).isNone) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hroot_a, Option.isNone_some,
            Bool.false_eq_true, not_false_eq_true]
        rw [hsub, Finset.sum_insert ha_not]
        have houts_eq : outs0.size = (S.vroot.getD a.val #[]).size := by simp [outs0, hr]
        have hsum_eq : ∑ b ∈ Finset.univ.filter (fun b : Fin n => (S'.rootN.getD b.val none).isNone),
            (S'.vroot.getD b.val #[]).size =
          ∑ b ∈ Finset.univ.filter (fun b : Fin n => (S'.rootN.getD b.val none).isNone),
            (S.vroot.getD b.val #[]).size := rfl
        rw [hsum_eq, houts_eq]
        omega
      have hunS : unS S' + ∑ v ∈ Drop, (F.upF.getD v.val #[]).size ≤ unS S := by
        dsimp only [unS]
        let A' := Finset.univ.filter (fun v : Fin F.M =>
          S'.inReg.getD v.val false = true ∨ S'.rootN.getD (F.own.getD v.val 0) none = some v.val)
        let A := Finset.univ.filter (fun v : Fin F.M =>
          S.inReg.getD v.val false = true ∨ S.rootN.getD (F.own.getD v.val 0) none = some v.val)
        have hdisj : Disjoint A' Drop := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [Finset.mem_filter] at hv1
          have hv_own : F.own.getD v.val 0 = a.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2.1
          have hv_ne : v.val ≠ e := (Finset.mem_filter.mp hv2).2.1
          rcases hv1.2 with hir | hrt
          · have h3 := hir3_get v.val v.isLt
            change S'.inReg.getD v.val false = _ at h3
            rw [h3] at hir; simp [v.isLt, hv2] at hir
          · rw [hv_own, hroot_a] at hrt; exact hv_ne (Option.some.inj hrt).symm
        have hsub : A' ∪ Drop ⊆ A := by
          intro v hv
          rw [Finset.mem_union] at hv
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases hv with hv1 | hv2
          · rw [Finset.mem_filter] at hv1
            rcases hv1.2 with hir | hrt
            · left
              have h3 := hir3_get v.val v.isLt
              change S'.inReg.getD v.val false = _ at h3
              rw [h3] at hir
              by_cases hm : ∃ hv : v.val < F.M, ⟨v.val, hv⟩ ∈ insert ⟨e, he_lt⟩ Drop
              · rw [if_pos hm] at hir; cases hir
              · rw [if_neg hm] at hir; exact hir
            · by_cases hown : F.own.getD v.val 0 = a.val
              · rw [hown, hroot_a] at hrt
                have : v.val = e := (Option.some.inj hrt).symm
                left; rw [this]; exact he_reg
              · right
                have hlt : F.own.getD v.val 0 < n := node_own_lt hF v.isLt
                have hne : (⟨F.own.getD v.val 0, hlt⟩ : Fin n) ≠ a := fun h => hown (congrArg Fin.val h)
                rwa [← hroot_other ⟨F.own.getD v.val 0, hlt⟩ hne]
          · left; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2.2
        calc ∑ v ∈ A', (F.upF.getD v.val #[]).size + ∑ v ∈ Drop, (F.upF.getD v.val #[]).size
            = ∑ v ∈ A' ∪ Drop, (F.upF.getD v.val #[]).size := (Finset.sum_union hdisj).symm
          _ ≤ ∑ v ∈ A, (F.upF.getD v.val #[]).size := Finset.sum_le_sum_of_subset hsub
      omega
    · have hunR : unR S' = unR S := by
        dsimp only [unR]
        congr 1; ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hba : b = a
        · subst hba; simp [hr, hroot_a]
        · simp [hroot_other b hba]
      have hunS : unS S' + (F.upF.getD r #[]).size +
          ∑ v ∈ Drop, (F.upF.getD v.val #[]).size ≤ unS S := by
        dsimp only [unS]
        let A' := Finset.univ.filter (fun v : Fin F.M =>
          S'.inReg.getD v.val false = true ∨ S'.rootN.getD (F.own.getD v.val 0) none = some v.val)
        let A := Finset.univ.filter (fun v : Fin F.M =>
          S.inReg.getD v.val false = true ∨ S.rootN.getD (F.own.getD v.val 0) none = some v.val)
        have hr_not_Drop : (⟨r, hr_lt⟩ : Fin F.M) ∉ Drop := fun hD => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2.2; rw [hr_nreg] at this; cases this
        have hr_ne_e : r ≠ e := fun h => by rw [h, he_reg] at hr_nreg; cases hr_nreg
        have hdisj : Disjoint A' (insert ⟨r, hr_lt⟩ Drop) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [Finset.mem_filter] at hv1
          rcases Finset.mem_insert.mp hv2 with rfl | hvD
          · rcases hv1.2 with hir | hrt
            · have h3 := hir3_get r hr_lt
              change S'.inReg.getD r false = _ at h3
              rw [h3] at hir
              by_cases hm : ∃ hv : r < F.M, ⟨r, hv⟩ ∈ insert ⟨e, he_lt⟩ Drop
              · rw [if_pos hm] at hir; cases hir
              · rw [if_neg hm] at hir; rw [hr_nreg] at hir; cases hir
            · rw [hr_own, hroot_a] at hrt; exact hr_ne_e (Option.some.inj hrt).symm
          · have hv_own : F.own.getD v.val 0 = a.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hvD).1).2.1
            have hv_ne : v.val ≠ e := (Finset.mem_filter.mp hvD).2.1
            rcases hv1.2 with hir | hrt
            · have h3 := hir3_get v.val v.isLt
              change S'.inReg.getD v.val false = _ at h3
              rw [h3] at hir; simp [v.isLt, hvD] at hir
            · rw [hv_own, hroot_a] at hrt; exact hv_ne (Option.some.inj hrt).symm
        have hsub : A' ∪ insert ⟨r, hr_lt⟩ Drop ⊆ A := by
          intro v hv
          rw [Finset.mem_union] at hv
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases hv with hv1 | hv2
          · rw [Finset.mem_filter] at hv1
            rcases hv1.2 with hir | hrt
            · left
              have h3 := hir3_get v.val v.isLt
              change S'.inReg.getD v.val false = _ at h3
              rw [h3] at hir
              by_cases hm : ∃ hv : v.val < F.M, ⟨v.val, hv⟩ ∈ insert ⟨e, he_lt⟩ Drop
              · rw [if_pos hm] at hir; cases hir
              · rw [if_neg hm] at hir; exact hir
            · by_cases hown : F.own.getD v.val 0 = a.val
              · rw [hown, hroot_a] at hrt
                have : v.val = e := (Option.some.inj hrt).symm
                left; rw [this]; exact he_reg
              · right
                have hlt : F.own.getD v.val 0 < n := node_own_lt hF v.isLt
                have hne : (⟨F.own.getD v.val 0, hlt⟩ : Fin n) ≠ a := fun h => hown (congrArg Fin.val h)
                rwa [← hroot_other ⟨F.own.getD v.val 0, hlt⟩ hne]
          · rcases Finset.mem_insert.mp hv2 with rfl | hvD
            · right; rw [hr_own, hr]
            · left; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hvD).1).2.2
        have hsum_ins : ∑ v ∈ insert (⟨r, hr_lt⟩ : Fin F.M) Drop, (F.upF.getD v.val #[]).size =
            (F.upF.getD r #[]).size + ∑ v ∈ Drop, (F.upF.getD v.val #[]).size :=
          Finset.sum_insert hr_not_Drop
        calc ∑ v ∈ A', (F.upF.getD v.val #[]).size + (F.upF.getD r #[]).size +
              ∑ v ∈ Drop, (F.upF.getD v.val #[]).size
            = ∑ v ∈ A', (F.upF.getD v.val #[]).size +
              ∑ v ∈ insert (⟨r, hr_lt⟩ : Fin F.M) Drop, (F.upF.getD v.val #[]).size := by omega
          _ = ∑ v ∈ A' ∪ insert ⟨r, hr_lt⟩ Drop, (F.upF.getD v.val #[]).size := (Finset.sum_union hdisj).symm
          _ ≤ ∑ v ∈ A, (F.upF.getD v.val #[]).size := Finset.sum_le_sum_of_subset hsub
      have houts_eq : outs0.size = (F.upF.getD r #[]).size := by simp [outs0, hr]
      omega
  dsimp only [alive, unR, unS] at halive_eq hpot
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt2_sz,
    by change inReg3.size = F.M; simp only [inReg3, Array.size_setIfInBounds, hir2_sz],
    by change rootN3.size = n; simp only [rootN3, Array.size_setIfInBounds, hrn_sz],
    fun b hb hba => by change rootN3.getD b none = _; rw [getD_setIfInBounds]; simp [hba],
    by change rootN3.getD a.val none = _; rw [getD_setIfInBounds]; simp [hrn_sz, a.isLt],
    ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro v hv hvo
    refine ⟨?_, hcnt2_oth v hv hvo⟩
    change inReg3.getD v false = _
    rw [hir3_get v hv]
    have hnot : (⟨v, hv⟩ : Fin F.M) ∉ insert ⟨e, he_lt⟩ Drop := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hD
      · have hve : v = e := congrArg Fin.val heq
        exact hvo (hve ▸ he_own)
      · exact hvo (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).2.1
    simp [hv, hnot]
  · intro v hv hvo be' b hge hgb
    have hbe_eq : be' = be := Fin.ext hge.symm
    subst hbe_eq
    change inReg3.getD v false = true ↔ _
    rw [hir3_iff_keep v hv hvo]
    have hb_eq : (⟨F.gid.getD v 0, node_gid_lt hF hv⟩ : Fin n) = b := Fin.ext hgb
    constructor
    · intro hvK
      rw [Finset.mem_filter] at hvK
      have hreg := (Finset.mem_filter.mp hvK.1).2.2
      exact hb_eq ▸ (hlt_agree v hv hvo hreg).mpr hvK.2
    · intro hlt'
      have hreg := hkeep_in_reg v hv hvo (hb_eq.symm ▸ hlt')
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvo, hreg⟩,
        (hlt_agree v hv hvo hreg).mp (hb_eq.symm ▸ hlt')⟩
  · intro v hv hvo hir3_v
    change inReg3.getD v false = true at hir3_v
    have hvK : (⟨v, hv⟩ : Fin F.M) ∈ Keep := (hir3_iff_keep v hv hvo).mp hir3_v
    have hv_old : (⟨v, hv⟩ : Fin F.M) ∈ oldReg := (Finset.mem_filter.mp hvK).1
    have hcnt2_eq := hcnt2_old ⟨v, hv⟩ hv_old
    dsimp only at hcnt2_eq
    have he_ir2 : inReg2.getD e false = true := by
      rw [hir2_get e he_lt]; simp [he_lt, he_not_Drop, he_reg]
    have hfilt_eq : (F.dnF.getD v #[]).toList.filter (fun u => inReg3.getD u false) =
        (F.dnF.getD v #[]).toList.filter (fun u => inReg2.getD u false && decide (u ≠ e)) := by
      apply List.filter_congr
      intro u hu_dn
      rw [getD_setIfInBounds]
      by_cases hue : u = e
      · subst hue; simp [hir2_sz, he_lt]
      · simp [hue]
    have hdiff := filter_length_sdiff_insert _ (fun u => inReg2.getD u false) e (hF.dnF_nodup v hv) he_ir2
    rw [← hfilt_eq] at hdiff
    have hmem_iff : v ∈ (F.upF.getD e #[]).toList ↔ e ∈ (F.dnF.getD v #[]).toList := by
      rw [hF.dnF_iff e he_lt v]; exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
    have hge : (if e ∈ (F.dnF.getD v #[]).toList then 1 else 0) ≤
        ((F.dnF.getD v #[]).toList.filter (fun u => inReg2.getD u false)).length := by
      split_ifs with hm
      · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, he_ir2⟩)
      · exact Nat.zero_le _
    have hcnt_form : cnt2.getD v 0 = (if v ∈ (F.upF.getD e #[]).toList then 1 else 0) +
        ((F.dnF.getD v #[]).toList.filter (fun u => inReg3.getD u false)).length := by
      rw [hcnt2_eq, hdiff]
      by_cases hm : e ∈ (F.dnF.getD v #[]).toList
      · rw [if_pos hm] at hge
        rw [if_pos (hmem_iff.mpr hm), if_pos hm]; omega
      · rw [if_neg (fun h => hm (hmem_iff.mp h)), if_neg hm]; omega
    refine ⟨hcnt_form, ?_⟩
    obtain ⟨u, hu_dn, hu_ek⟩ := hkeep_pred ⟨v, hv⟩ hvK
    rw [hcnt_form]
    rcases hu_ek with hue | huK
    · have : e ∈ (F.dnF.getD v #[]).toList := hue ▸ hu_dn
      rw [if_pos (hmem_iff.mpr this)]; omega
    · have hu_own : F.own.getD u.val 0 = a.val := (Finset.mem_filter.mp (Finset.mem_filter.mp huK).1).2.1
      have hu_ir3 : inReg3.getD u.val false = true := (hir3_iff_keep u.val u.isLt hu_own).mpr huK
      have hm : u.val ∈ (F.dnF.getD v #[]).toList.filter (fun z => inReg3.getD z false) :=
        List.mem_filter.mpr ⟨hu_dn, hu_ir3⟩
      have := List.length_pos_of_mem hm; omega
  · intro v hv hir3_v
    change inReg3.getD v false = true at hir3_v
    rw [hir3_get v hv] at hir3_v
    by_cases hm : ∃ hv' : v < F.M, ⟨v, hv'⟩ ∈ insert ⟨e, he_lt⟩ Drop
    · rw [if_pos hm] at hir3_v; cases hir3_v
    · rw [if_neg hm] at hir3_v; exact hir3_v
  · change inReg3.getD e false = false
    rw [getD_setIfInBounds]; simp [hir2_sz, he_lt]
  · have houts_len : outs0.toList.length = outs0.size := Array.length_toList
    omega

end HMAdvanceProof

theorem solution :
    ∀ (n : ℕ) (H H' : Market (Fin n)) (I : HassePres n) (p : Fin n)
      (X : Equiv.Perm (Fin n)) (fuel : ℕ)
      (s : HMState (Qset H' X p)) (S : HMSt)
      (a : Fin n) (y_old : Tilde (Qset H' X p)) (e c0 : ℕ),
      Represents I H → H.IsCore X → IsPImprovement p H H' →
      HMReachable H' X p (Qset H' X p) s →
      let F := ((preprocess I).run 0).1
      F.M < fuel →
      S.cnt.size = F.M → S.inReg.size = F.M → S.rootN.size = n →
      Sum.inl a ∉ s.R → s.Y (.inl a) = some y_old →
      ((S.rootN.getD a.val none = none ∧ tildeIota p y_old = p ∧
        (S.vroot.getD a.val #[]).toList.Nodup ∧
        (∀ v ∈ (S.vroot.getD a.val #[]).toList,
          v < F.M ∧ F.own.getD v 0 = a.val ∧ S.inReg.getD v false = true)) ∨
       (∃ r < F.M, S.rootN.getD a.val none = some r ∧
        F.own.getD r 0 = a.val ∧ F.gid.getD r 0 = (tildeIota p y_old).val ∧
        S.inReg.getD r false = false ∧ (a ≠ p → tildeIota p y_old ≠ p))) →
      (∀ v < F.M, F.own.getD v 0 = a.val →
        ∀ b : Fin n, F.gid.getD v 0 = b.val →
          (S.inReg.getD v false = true ↔ H'.lt a (tildeIota p y_old) b)) →
      (∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
        let outs0 := match S.rootN.getD a.val none with
          | none => S.vroot.getD a.val #[]
          | some r => F.upF.getD r #[]
        S.cnt.getD v 0 =
          (if v ∈ outs0.toList then 1 else 0) +
          ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length ∧
        0 < S.cnt.getD v 0) →
      e < F.M → F.own.getD e 0 = a.val → S.inReg.getD e false = true →
      let res := (hmAdvance F fuel S a.val e).run c0
      let S' := res.1
      let alive (T : HMSt) : ℕ :=
        (Finset.univ.filter (fun v : Fin F.M => T.inReg.getD v.val false = true)).card
      let unR (T : HMSt) : ℕ :=
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => (T.rootN.getD b.val none).isNone),
          (T.vroot.getD b.val #[]).size
      let unS (T : HMSt) : ℕ :=
        ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
            T.inReg.getD v.val false = true ∨
            T.rootN.getD (F.own.getD v.val 0) none = some v.val),
          (F.upF.getD v.val #[]).size
      S'.inQ = S.inQ ∧ S'.Y = S.Y ∧ S'.Yin = S.Yin ∧ S'.R = S.R ∧
      S'.vroot = S.vroot ∧ S'.inL = S.inL ∧ S'.inP = S.inP ∧
      S'.active = S.active ∧ S'.blocked = S.blocked ∧
      S'.cnt.size = F.M ∧ S'.inReg.size = F.M ∧ S'.rootN.size = n ∧
      (∀ b < n, b ≠ a.val → S'.rootN.getD b none = S.rootN.getD b none) ∧
      S'.rootN.getD a.val none = some e ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val →
        S'.inReg.getD v false = S.inReg.getD v false ∧ S'.cnt.getD v 0 = S.cnt.getD v 0) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val →
        ∀ be b : Fin n, F.gid.getD e 0 = be.val → F.gid.getD v 0 = b.val →
          (S'.inReg.getD v false = true ↔ H'.lt a be b)) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val → S'.inReg.getD v false = true →
        S'.cnt.getD v 0 =
          (if v ∈ (F.upF.getD e #[]).toList then 1 else 0) +
          ((F.dnF.getD v #[]).toList.filter (fun u => S'.inReg.getD u false)).length ∧
        0 < S'.cnt.getD v 0) ∧
      (∀ v < F.M, S'.inReg.getD v false = true → S.inReg.getD v false = true) ∧
      S'.inReg.getD e false = false ∧
      alive S' < alive S ∧
      res.2 + 5 * unR S' + 5 * unS S' + 4 * alive S' ≤
        c0 + 6 + 5 * unR S + 5 * unS S + 4 * alive S := by
  intro n H H' I p X fuel s S a y_old e c0 hI hX hH hs
  exact HMAdvanceProof.hmAdvance_spec_aux H H' I p X ((preprocess I).run 0).1 fuel s S a y_old e c0
    hI (HMAdvanceProof.validFlat_of_preprocess0 H I hI) hX hH hs
