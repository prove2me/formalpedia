-- Prove2me | solution 1 for HousingImprove.hmMain_init_spec
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T18:31:55.623458+00:00
-- url     : https://prove2.me/submissions/b44265cf-2b32-456d-8238-15873774d592

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Definitions.hex_e2.hex_b3.Def_HousingImprove_hmImproveProg
import Theorems.hex_c4.hex_f8.Thm_HousingImprove_preprocess_spec
import Theorems.hex_75.hex_61.Thm_HousingImprove_hmInitAgent_spec

open HousingImprove

namespace HMMainInitProof

lemma run_pure {α : Type} (a : α) (c : ℕ) : (pure a : Prog α).run c = (a, c) := rfl
lemma run_bind {α β : Type} (p : Prog α) (f : α → Prog β) (c : ℕ) :
    (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := rfl
lemma run_opn {α : Type} (k : ℕ) (a : α) (c : ℕ) : (opn k a).run c = (a, c + k) := rfl
lemma run_rd {α : Type} (A : Array α) (i : ℕ) (d : α) (c : ℕ) :
    (rd A i d).run c = (A.getD i d, c + 1) := rfl
lemma run_wr {α : Type} (A : Array α) (i : ℕ) (v : α) (c : ℕ) :
    (wr A i v).run c = (A.setIfInBounds i v, c + 1) := rfl
lemma run_push {α : Type} (A : Array α) (v : α) (c : ℕ) :
    (push A v).run c = (A.push v, c + 1) := rfl
lemma run_pushAt {α : Type} (A : Array (Array α)) (i : ℕ) (v : α) (c : ℕ) :
    (pushAt A i v).run c = (A.modify i (·.push v), c + 1) := rfl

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

lemma getD_setIfInBounds {α : Type} (A : Array α) (i j : ℕ) (v d : α) :
    (A.setIfInBounds i v).getD j d = if j = i ∧ i < A.size then v else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Ne.symm hji]
  · simp [Array.getD, hi, Array.setIfInBounds]

lemma getD_modify {α : Type} (A : Array α) (i j : ℕ) (f : α → α) (d : α) :
    (A.modify i f).getD j d = if j = i ∧ i < A.size then f (A.getD i d) else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]
      exact Array.getElem_modify_self ..
    · by_cases hj : j < A.size
      · simp [Array.getD, hi, hj, hji]
        exact Array.getElem_modify_of_ne (Ne.symm hji) ..
      · simp [Array.getD, hi, hj, hji]
  · by_cases hj : j < A.size
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [Array.getD, hi, hj, Ne.symm hne]
      exact Array.getElem_modify_of_ne hne ..
    · simp [Array.getD, hi, hj]

def enc {n : ℕ} {Q : Set (Fin n)} : Tilde Q → ℕ :=
  Sum.elim Fin.val (fun q => n + q.1.val)

lemma enc_inj {n : ℕ} {Q : Set (Fin n)} : Function.Injective (@enc n Q) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (Fin.ext h)
    | inr q => simp only [enc, Sum.elim_inl, Sum.elim_inr] at h; omega
  | inr q1 =>
    cases y with
    | inl b => simp only [enc, Sum.elim_inl, Sum.elim_inr] at h; omega
    | inr q2 =>
      simp only [enc, Sum.elim_inr] at h
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))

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

lemma card_le_M {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) : n ≤ F.M := by
  have hsum : ∀ k ≤ n, k ≤ F.off.getD k 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have h1 := ih (by omega)
      have hstep := hF.off_step ⟨k, by omega⟩
      dsimp only at hstep
      have hacc : H.Acceptable ⟨k, by omega⟩ ⟨k, by omega⟩ := (H.isStrictOrder _).irrefl _
      have hmem : (⟨k, by omega⟩ : Fin n) ∈ I.verts ⟨k, by omega⟩ := ((hI _).2.1 _).mpr hacc
      have hpos : 0 < (I.verts ⟨k, by omega⟩).length := List.length_pos_of_mem hmem
      omega
  have := hsum n le_rfl
  rw [hF.off_n] at this
  exact this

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

private lemma finRange_split {n : ℕ} {pre suf : List (Fin n)} {a : Fin n}
    (h : pre ++ a :: suf = List.finRange n) :
    pre.length = a.val ∧ ∀ b : Fin n, b ∈ pre ↔ b.val < a.val := by
  have hlen : pre.length < (List.finRange n).length := by
    rw [← h, List.length_append, List.length_cons]; omega
  have hget : (List.finRange n)[pre.length]'hlen = a := by
    have : (pre ++ a :: suf)[pre.length]'(by simp) = a := by simp
    simpa [h] using this
  have hval : pre.length = a.val := by
    have := congrArg Fin.val hget
    simpa [List.getElem_finRange] using this
  refine ⟨hval, fun b => ?_⟩
  constructor
  · intro hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hgi : (pre ++ a :: suf)[i]'(by simp; omega) = pre[i] := List.getElem_append_left hi
    have : (List.finRange n)[i]'(by rw [List.length_finRange]; omega) = pre[i] := by
      simpa [h] using hgi
    have hv := congrArg Fin.val this
    simp only [List.getElem_finRange, Fin.val_cast] at hv
    omega
  · intro hlt
    have hi : b.val < pre.length := by omega
    have hgi : (pre ++ a :: suf)[b.val]'(by simp; omega) = pre[b.val] := List.getElem_append_left hi
    have hgf : (List.finRange n)[b.val]'(by rw [List.length_finRange]; exact b.isLt) = b :=
      Fin.ext (by simp)
    have : pre[b.val] = b := by
      rw [← hgi]; simpa [h] using hgf
    rw [← this]; exact List.getElem_mem hi

private lemma hmInit_cnt_pos {n : ℕ} {H H' : Market (Fin n)} {I I' : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (hI : Represents I H) (hI' : Represents I' H') (hF : ValidFlat H I F)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (a : Fin n) (S : HMSt)
    (huse_root : (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) →
      S.rootN.getD a.val none = none ∧
      ∀ v, v ∈ (S.vroot.getD a.val #[]).toList ↔
        ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
          ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ I'.up a p)
    (hnuse_root : ¬ (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) →
      ∃ x0 < F.M, S.rootN.getD a.val none = some x0 ∧
        F.own.getD x0 0 = a.val ∧ F.gid.getD x0 0 = (X a).val)
    (hreg : ∀ v < F.M, F.own.getD v 0 = a.val → ∀ b : Fin n, F.gid.getD v 0 = b.val →
      (S.inReg.getD v false = true ↔
        ((a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) ∧ H'.lt a p b) ∨
        (¬ (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) ∧ H'.lt a (X a) b)))
    (hcnt : ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
      let outs0 := match S.rootN.getD a.val none with
        | none => S.vroot.getD a.val #[]
        | some x0 => F.upF.getD x0 #[]
      S.cnt.getD v 0 =
        (if v ∈ outs0.toList then 1 else 0) +
        ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length) :
    ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true → 0 < S.cnt.getD v 0 := by
  intro v hv hvo hvr
  have hcnt_v := hcnt v hv hvo hvr
  rw [hcnt_v]
  set bv : Fin n := ⟨F.gid.getD v 0, node_gid_lt hF hv⟩
  by_cases huse : a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)
  · obtain ⟨hrn, hvroot_iff⟩ := huse_root huse
    rw [hrn]
    have hlt_pb : H'.lt a p bv := by
      have := (hreg v hv hvo bv rfl).mp hvr
      rcases this with ⟨_, h⟩ | ⟨hn, _⟩
      · exact h
      · exact absurd huse hn
    have hp_acc' : H'.Acceptable a p := by
      rcases huse with haQ | ⟨hxp, _⟩
      · intro hpa
        have hxa : H'.lt a (X a) a := (H'.isStrictOrder a).trans _ _ _ haQ.2 hpa
        have hxp : X a ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ haQ.2)
        have hxaH : H.lt a (X a) a := ((imp_props hH).2.1 a (X a) a hxp haQ.1).mp hxa
        exact hX.1 a hxaH
      · intro hpa
        exact hX.1 a (hxp.symm ▸ (imp_props hH).2.2.2 a a hpa)
    obtain ⟨d, hd_ge, hcov'⟩ := exists_cover_up H' a p bv hlt_pb
    rcases hd_ge with hdp | hlt_pd
    · subst d
      have hbv_up : bv ∈ I'.up a p := ((hI' a).2.2.1 p bv).mpr ⟨hp_acc', hcov'.1, hcov'.2⟩
      have hv_vr : v ∈ (S.vroot.getD a.val #[]).toList :=
        (hvroot_iff v).mpr ⟨hv, hvo, node_gid_lt hF hv, hbv_up⟩
      rw [if_pos hv_vr]; omega
    · have hd_ne_p : d ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hlt_pd)
      have hbv_ne_p : bv ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hlt_pb)
      have hd_acc' : H'.Acceptable a d := fun hda => hp_acc' ((H'.isStrictOrder a).trans _ _ _ hlt_pd hda)
      have hd_acc : H.Acceptable a d := (imp_acc_ne_p hH a d hd_ne_p).mp hd_acc'
      obtain ⟨u, hu_lt, hu_own, hu_gid⟩ := exists_node_of_acc hI hF a d hd_acc
      have hcov_H : Covers H a d bv := by
        refine ⟨((imp_props hH).2.1 a d bv hd_ne_p hbv_ne_p).mp hcov'.1, ?_⟩
        rintro ⟨z, hdz, hzb⟩
        have hzp : z ≠ p := fun h => by
          subst z
          have hdp' := (imp_props hH).2.2.1 a d hdz
          exact (H'.isStrictOrder a).irrefl p ((H'.isStrictOrder a).trans _ _ _ hlt_pd hdp')
        exact hcov'.2 ⟨z, ((imp_props hH).2.1 a d z hd_ne_p hzp).mpr hdz,
          ((imp_props hH).2.1 a z bv hzp hbv_ne_p).mpr hzb⟩
      have hu_dn : u ∈ (F.dnF.getD v #[]).toList := by
        rw [dnF_mem_iff hI hF hv u]
        refine ⟨hu_lt, by rw [hu_own, hvo], ?_⟩
        have h1 : (⟨F.own.getD v 0, node_own_lt hF hv⟩ : Fin n) = a := Fin.ext hvo
        have h2 : (⟨F.gid.getD u 0, node_gid_lt hF hu_lt⟩ : Fin n) = d := Fin.ext hu_gid
        rw [h1, h2]; exact hcov_H
      have hu_reg : S.inReg.getD u false = true :=
        (hreg u hu_lt hu_own d hu_gid).mpr (Or.inl ⟨huse, hlt_pd⟩)
      have hm : u ∈ (F.dnF.getD v #[]).toList.filter (fun z => S.inReg.getD z false) :=
        List.mem_filter.mpr ⟨hu_dn, hu_reg⟩
      have := List.length_pos_of_mem hm
      omega
  · obtain ⟨x0, hx0_lt, hrn, hx0_own, hx0_gid⟩ := hnuse_root huse
    rw [hrn]
    have hlt_xb' : H'.lt a (X a) bv := by
      have := (hreg v hv hvo bv rfl).mp hvr
      rcases this with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h huse
      · exact h
    have hlt_xb : H.lt a (X a) bv := by
      by_cases hap : a = p
      · rw [hap] at hlt_xb' ⊢; rw [← (imp_props hH).1]; exact hlt_xb'
      · have hxp : X a ≠ p := fun h => huse (Or.inr ⟨h, hap⟩)
        have hbv_ne_p : bv ≠ p := fun h => huse (Or.inl ⟨hap, h ▸ hlt_xb'⟩)
        exact ((imp_props hH).2.1 a (X a) bv hxp hbv_ne_p).mp hlt_xb'
    obtain ⟨d, hd_ge, hcov_H⟩ := exists_cover_up H a (X a) bv hlt_xb
    have hd_acc : H.Acceptable a d := by
      rcases hd_ge with rfl | hxd
      · exact hX.1 a
      · intro hda; exact hX.1 a ((H.isStrictOrder a).trans _ _ _ hxd hda)
    obtain ⟨u, hu_lt, hu_own, hu_gid⟩ := exists_node_of_acc hI hF a d hd_acc
    have hu_dn : u ∈ (F.dnF.getD v #[]).toList := by
      rw [dnF_mem_iff hI hF hv u]
      refine ⟨hu_lt, by rw [hu_own, hvo], ?_⟩
      have h1 : (⟨F.own.getD v 0, node_own_lt hF hv⟩ : Fin n) = a := Fin.ext hvo
      have h2 : (⟨F.gid.getD u 0, node_gid_lt hF hu_lt⟩ : Fin n) = d := Fin.ext hu_gid
      rw [h1, h2]; exact hcov_H
    rcases hd_ge with rfl | hxd
    · have hu_eq : u = x0 := node_inj hI hF hu_lt hx0_lt (by rw [hu_own, hx0_own]) (by rw [hu_gid, hx0_gid])
      have hv_up : v ∈ (F.upF.getD x0 #[]).toList := ((hF.dnF_iff x0 hx0_lt v).mp (hu_eq ▸ hu_dn)).2
      rw [if_pos hv_up]; omega
    · have hxd' : H'.lt a (X a) d := by
        by_cases hap : a = p
        · rw [hap] at hxd ⊢; rw [(imp_props hH).1]; exact hxd
        · have hxp : X a ≠ p := fun h => huse (Or.inr ⟨h, hap⟩)
          have hdp : d ≠ p := fun h => huse (Or.inl ⟨hap, (imp_props hH).2.2.1 a (X a) (h ▸ hxd)⟩)
          exact ((imp_props hH).2.1 a (X a) d hxp hdp).mpr hxd
      have hu_reg : S.inReg.getD u false = true :=
        (hreg u hu_lt hu_own d hu_gid).mpr (Or.inr ⟨huse, hxd'⟩)
      have hm : u ∈ (F.dnF.getD v #[]).toList.filter (fun z => S.inReg.getD z false) :=
        List.mem_filter.mpr ⟨hu_dn, hu_reg⟩
      have := List.length_pos_of_mem hm
      omega

private lemma hmMain_init1_spec {n : ℕ} {H H' : Market (Fin n)} {I I' : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (hI : Represents I H) (hI' : Represents I' H') (hF : ValidFlat H I F)
    (hFeq : F = ((preprocess I).run 0).1)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (fuel c0 : ℕ) (hfuel : F.M < fuel) :
    let pos0 := Array.replicate n 0
    let mem0 := Array.replicate n 0
    let mark0 := Array.replicate n 0
    let vis0 := Array.replicate F.M false
    let S0 : HMSt :=
      { inQ := Array.replicate n false, Y := Array.replicate (2 * n) none,
        Yin := Array.replicate (2 * n) none, R := Array.replicate (2 * n) false,
        inReg := Array.replicate F.M false, cnt := Array.replicate F.M 0,
        rootN := Array.replicate n none, vroot := Array.replicate n #[],
        inL := Array.replicate n #[], inP := Array.replicate n 0,
        active := #[], blocked := #[] }
    let res := (forL (List.finRange n) (pos0, mem0, mark0, vis0, S0)
      fun (pos, mem, mark, vis, S) a => hmInitAgent I I' X p F fuel pos mem mark vis S a).run c0
    let S := res.1.2.2.2.2
    res.2 ≤ c0 + n + 60 * I.size ∧
    S.inQ.size = n ∧ S.rootN.size = n ∧ S.vroot.size = n ∧
    S.inReg.size = F.M ∧ S.cnt.size = F.M ∧ S.inL.size = n ∧
    S.Y = Array.replicate (2 * n) none ∧ S.Yin = Array.replicate (2 * n) none ∧
    S.R = Array.replicate (2 * n) false ∧ S.inP = Array.replicate n 0 ∧
    S.active = #[] ∧ S.blocked = #[] ∧
    (∀ a : Fin n, S.inQ.getD a.val false = true ↔ a ∈ Qset H' X p) ∧
    (∀ a : Fin n, (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) →
      S.rootN.getD a.val none = none ∧ (S.vroot.getD a.val #[]).toList.Nodup ∧
      ∀ v, v ∈ (S.vroot.getD a.val #[]).toList ↔
        ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
          ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ I'.up a p) ∧
    (∀ a : Fin n, ¬ (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) →
      ∃ x0 < F.M, S.rootN.getD a.val none = some x0 ∧
        F.own.getD x0 0 = a.val ∧ F.gid.getD x0 0 = (X a).val ∧
        S.vroot.getD a.val #[] = #[]) ∧
    (∀ a : Fin n, ∀ v < F.M, F.own.getD v 0 = a.val →
      ∀ b : Fin n, F.gid.getD v 0 = b.val →
        (S.inReg.getD v false = true ↔
          ((a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) ∧ H'.lt a p b) ∨
          (¬ (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) ∧ H'.lt a (X a) b))) ∧
    (∀ a : Fin n, ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
      let outs0 := match S.rootN.getD a.val none with
        | none => S.vroot.getD a.val #[]
        | some x0 => F.upF.getD x0 #[]
      S.cnt.getD v 0 =
        (if v ∈ outs0.toList then 1 else 0) +
        ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length) ∧
    (∀ u < n, (S.inL.getD u #[]).toList.Nodup ∧
      ∀ v, v ∈ (S.inL.getD u #[]).toList ↔
        v < F.M ∧ F.gid.getD v 0 = u ∧ S.inReg.getD v false = true) := by
  let pos0 := Array.replicate n 0
  let mem0 := Array.replicate n 0
  let mark0 := Array.replicate n 0
  let vis0 := Array.replicate F.M false
  let S0 : HMSt :=
    { inQ := Array.replicate n false, Y := Array.replicate (2 * n) none,
      Yin := Array.replicate (2 * n) none, R := Array.replicate (2 * n) false,
      inReg := Array.replicate F.M false, cnt := Array.replicate F.M 0,
      rootN := Array.replicate n none, vroot := Array.replicate n #[],
      inL := Array.replicate n #[], inP := Array.replicate n 0,
      active := #[], blocked := #[] }
  let body := fun (st : Array ℕ × Array ℕ × Array ℕ × Array Bool × HMSt) (a : Fin n) =>
    hmInitAgent I I' X p F fuel st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 a
  let costA : Fin n → ℕ := fun a =>
    1 + 60 * ((I.verts a).length + ((I.verts a).map fun b => (I.up a b).length).sum)
  have hL := forL_ind (List.finRange n) (pos0, mem0, mark0, vis0, S0) c0 body
    (fun pre _ st c =>
      let pos := st.1; let mem := st.2.1; let mark := st.2.2.1
      let vis := st.2.2.2.1; let S := st.2.2.2.2
      c ≤ c0 + (pre.map costA).sum ∧
      pos.size = n ∧ mem.size = n ∧ mark.size = n ∧ vis.size = F.M ∧
      S.inQ.size = n ∧ S.rootN.size = n ∧ S.vroot.size = n ∧
      S.inReg.size = F.M ∧ S.cnt.size = F.M ∧ S.inL.size = n ∧
      S.Y = S0.Y ∧ S.Yin = S0.Yin ∧ S.R = S0.R ∧ S.inP = S0.inP ∧
      S.active = #[] ∧ S.blocked = #[] ∧
      (∀ b < n, mem.getD b 0 ≤ pre.length) ∧
      (∀ b < n, mark.getD b 0 ≤ pre.length) ∧
      (∀ v < F.M, pre.length ≤ F.own.getD v 0 →
        vis.getD v false = false ∧ S.inReg.getD v false = false ∧ S.cnt.getD v 0 = 0) ∧
      (∀ a : Fin n, a.val < pre.length →
        (S.inQ.getD a.val false = true ↔ a ∈ Qset H' X p) ∧
        ((a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) →
          S.rootN.getD a.val none = none ∧ (S.vroot.getD a.val #[]).toList.Nodup ∧
          ∀ v, v ∈ (S.vroot.getD a.val #[]).toList ↔
            ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
              ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ I'.up a p) ∧
        (¬ (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) →
          ∃ x0 < F.M, S.rootN.getD a.val none = some x0 ∧
            F.own.getD x0 0 = a.val ∧ F.gid.getD x0 0 = (X a).val ∧
            S.vroot.getD a.val #[] = #[]) ∧
        (∀ v < F.M, F.own.getD v 0 = a.val →
          ∀ b : Fin n, F.gid.getD v 0 = b.val →
            (S.inReg.getD v false = true ↔
              ((a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) ∧ H'.lt a p b) ∨
              (¬ (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) ∧ H'.lt a (X a) b))) ∧
        (∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
          let outs0 := match S.rootN.getD a.val none with
            | none => S.vroot.getD a.val #[]
            | some x0 => F.upF.getD x0 #[]
          S.cnt.getD v 0 =
            (if v ∈ outs0.toList then 1 else 0) +
            ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length)) ∧
      (∀ u < n, (S.inL.getD u #[]).toList.Nodup ∧
        ∀ v, v ∈ (S.inL.getD u #[]).toList ↔
          v < F.M ∧ F.own.getD v 0 < pre.length ∧ F.gid.getD v 0 = u ∧ S.inReg.getD v false = true))
    (by
      refine ⟨by simp, by simp [pos0], by simp [mem0], by simp [mark0], by simp [vis0],
        by simp [S0], by simp [S0], by simp [S0], by simp [S0], by simp [S0], by simp [S0],
        rfl, rfl, rfl, rfl, rfl, rfl,
        fun b hb => by simp [mem0, Array.getD, hb],
        fun b hb => by simp [mark0, Array.getD, hb],
        fun v hv _ => by simp [vis0, S0, Array.getD, hv],
        fun a ha => by simp at ha,
        fun u hu => by simp [S0, Array.getD, hu]⟩)
    (fun pre a suf st c hpre hP => by
      obtain ⟨hpre_len, _⟩ := finRange_split hpre
      rcases st with ⟨pos, mem, mark, vis, S⟩
      dsimp only at hP
      obtain ⟨hc, hpos_s, hmem_s, hmark_s, hvis_s, hinQ_s, hrn_s, hvr_s, hir_s, hcnt_s, hinL_s,
        hY, hYin, hR, hinP, hact, hblk, hmem_le, hmark_le, huninit, hdone, hinL_spec⟩ := hP
      have hsp := hmInitAgent_spec n H H' I I' p X fuel pos mem mark vis S a (c + 1) hI hI' hX hH
      dsimp only at hsp
      rw [← hFeq] at hsp
      have hsp' := hsp hfuel hpos_s hmem_s hmark_s hvis_s hinQ_s hrn_s hvr_s hir_s hcnt_s hinL_s
        (fun b hb => hpre_len ▸ hmem_le b hb)
        (fun b hb => hpre_len ▸ hmark_le b hb)
        (fun v hv hvo => (huninit v hv (by omega)).1)
        (fun v hv hvo => (huninit v hv (by omega)).2.1)
        (fun v hv hvo => (huninit v hv (by omega)).2.2)
      obtain ⟨⟨pos', mem', mark', vis', S'⟩, c', hrun⟩ : ∃ x y,
          (body (pos, mem, mark, vis, S) a).run (c + 1) = (x, y) := ⟨⟨_, _, _, _, _⟩, _, rfl⟩
      rw [hrun]
      dsimp only [body] at hrun
      rw [hrun] at hsp'; dsimp only at hsp'
      obtain ⟨hc', hpos', hmem', hmark', hvis', hinQ', hrn', hvr', hir', hcnt', hinL',
        hY', hYin', hR', hinP', hact', hblk', hmem_le', hmark_le', hoth_v, hoth_b,
        hinQ_a, huse_a, hnuse_a, hreg_a, hcnt_a, hinL_a⟩ := hsp'
      have hlen_app : (pre ++ [a]).length = a.val + 1 := by simp [hpre_len]
      refine ⟨by
          have hsum : ((pre ++ [a]).map costA).sum = (pre.map costA).sum + costA a := by simp
          rw [hsum]
          have hcost_a : costA a = 1 + 60 * ((I.verts a).length + ((I.verts a).map fun b => (I.up a b).length).sum) := rfl
          change c' ≤ c0 + ((pre.map costA).sum + costA a)
          omega,
        hpos', hmem', hmark', hvis', hinQ', hrn', hvr', hir', hcnt', hinL',
        hY'.trans hY, hYin'.trans hYin, hR'.trans hR, hinP'.trans hinP, hact'.trans hact, hblk'.trans hblk,
        fun b hb => hlen_app.symm ▸ hmem_le' b hb,
        fun b hb => hlen_app.symm ▸ hmark_le' b hb,
        ?_, ?_, ?_⟩
      · intro v hv hge
        have hne : F.own.getD v 0 ≠ a.val := by omega
        have ⟨h1, h2, h3⟩ := hoth_v v hv hne
        have ⟨u1, u2, u3⟩ := huninit v hv (by omega)
        exact ⟨h1.trans u1, h2.trans u2, h3.trans u3⟩
      · intro b hb
        by_cases hba : b = a
        · subst hba; exact ⟨hinQ_a, huse_a, hnuse_a, hreg_a, hcnt_a⟩
        · have hbv_ne : b.val ≠ a.val := Fin.val_ne_of_ne hba
          have hbv_lt : b.val < pre.length := by omega
          obtain ⟨d1, d2, d3, d4, d5⟩ := hdone b hbv_lt
          obtain ⟨ob1, ob2, ob3⟩ := hoth_b b.val b.isLt hbv_ne
          refine ⟨by rw [ob1]; exact d1,
            fun h => by rw [ob2, ob3]; exact d2 h,
            fun h => by rw [ob2, ob3]; exact d3 h,
            fun v hv hvo c hgc => by rw [(hoth_v v hv (by omega)).2.1]; exact d4 v hv hvo c hgc,
            fun v hv hvo hirv => by
              have hov := hoth_v v hv (by omega)
              rw [hov.2.1] at hirv
              rw [hov.2.2, ob2, ob3]
              have hfilt : (F.dnF.getD v #[]).toList.filter (fun u => S'.inReg.getD u false) =
                  (F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false) := by
                apply List.filter_congr
                intro u hu_dn
                obtain ⟨hu_lt, hu_own, _⟩ := (dnF_mem_iff hI hF hv u).mp hu_dn
                rw [(hoth_v u hu_lt (by omega)).2.1]
              rw [hfilt]; exact d5 v hv hvo hirv⟩
      · intro u hu
        obtain ⟨added, hcat, hadd_nd, hadd_iff⟩ := hinL_a u hu
        obtain ⟨hprev_nd, hprev_iff⟩ := hinL_spec u hu
        refine ⟨?_, ?_⟩
        · rw [hcat, List.nodup_append]
          refine ⟨hprev_nd, hadd_nd, fun x hx y hy hxy => ?_⟩
          subst hxy
          have h1 := (hprev_iff x).mp hx
          have h2 := (hadd_iff x).mp hy
          omega
        · intro v
          rw [hcat, List.mem_append, hprev_iff v, hadd_iff v]
          constructor
          · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
            · exact ⟨h1, by omega, h3, by rw [(hoth_v v h1 (by omega)).2.1]; exact h4⟩
            · exact ⟨h1, by omega, h3, h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            by_cases hvo : F.own.getD v 0 = a.val
            · exact Or.inr ⟨h1, hvo, h3, h4⟩
            · exact Or.inl ⟨h1, by omega, h3, by rw [← (hoth_v v h1 hvo).2.1]; exact h4⟩)
  dsimp only at hL
  obtain ⟨hc, _, _, _, _, hinQ_s, hrn_s, hvr_s, hir_s, hcnt_s, hinL_s,
    hY, hYin, hR, hinP, hact, hblk, _, _, _, hdone, hinL_spec⟩ := hL
  have hsum_cost : ((List.finRange n).map costA).sum = n + 60 * I.size := by
    rw [← Fin.sum_univ_def]
    dsimp only [costA]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [HassePres.size]
  have hc' : ((forL (List.finRange n) (pos0, mem0, mark0, vis0, S0)
      (fun (pos, mem, mark, vis, S) a =>
        hmInitAgent I I' X p F fuel pos mem mark vis S a)).run c0).2 ≤ c0 + n + 60 * I.size := by
    change ((forL (List.finRange n) (pos0, mem0, mark0, vis0, S0) body).run c0).2 ≤ _
    omega
  refine ⟨hc', hinQ_s, hrn_s, hvr_s, hir_s, hcnt_s, hinL_s, hY, hYin, hR, hinP, hact, hblk,
    fun a => (hdone a (by simp)).1,
    fun a => (hdone a (by simp)).2.1,
    fun a => (hdone a (by simp)).2.2.1,
    fun a => (hdone a (by simp)).2.2.2.1,
    fun a => (hdone a (by simp)).2.2.2.2,
    fun u hu => ⟨(hinL_spec u hu).1, fun v => by
      rw [(hinL_spec u hu).2 v]
      simp only [List.length_finRange]
      exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ => ⟨h1, node_own_lt hF h1, h3, h4⟩⟩⟩⟩

private abbrev hmInitYBody {n : ℕ} (F : Flat) (X : Equiv.Perm (Fin n)) (p : Fin n)
    (S : HMSt) (a : Fin n) : Prog HMSt := do
  let q ← rd S.inQ a.val false
  let xa ← opn 1 (X a).val
  if q then
    let Y ← wr S.Y a.val (some (n + a.val))
    let Yin ← wr S.Yin (n + a.val) (some a.val)
    let active ← push S.active xa
    let inL ← pushAt S.inL p.val (F.M + a.val)
    pure { S with Y := Y, Yin := Yin, active := active, inL := inL }
  else
    let Y ← wr S.Y a.val (some xa)
    let Yin ← wr S.Yin xa (some a.val)
    let R ← wr S.R (n + a.val) true
    pure { S with Y := Y, Yin := Yin, R := R }

private lemma hmInitY_body_spec {n : ℕ} (F : Flat) (X : Equiv.Perm (Fin n)) (p : Fin n)
    (S : HMSt) (a : Fin n) (c : ℕ) :
    (S.inQ.getD a.val false = true →
      (hmInitYBody F X p S a).run c =
        ({ S with Y := S.Y.setIfInBounds a.val (some (n + a.val)),
                  Yin := S.Yin.setIfInBounds (n + a.val) (some a.val),
                  active := S.active.push (X a).val,
                  inL := S.inL.modify p.val (·.push (F.M + a.val)) }, c + 6)) ∧
    (S.inQ.getD a.val false = false →
      (hmInitYBody F X p S a).run c =
        ({ S with Y := S.Y.setIfInBounds a.val (some (X a).val),
                  Yin := S.Yin.setIfInBounds (X a).val (some a.val),
                  R := S.R.setIfInBounds (n + a.val) true }, c + 5)) := by
  constructor
  · intro hq
    simp only [hmInitYBody, run_bind, run_rd, run_opn, hq, ↓reduceIte, run_wr, run_push, run_pushAt, run_pure]
  · intro hq
    simp only [hmInitYBody, run_bind, run_rd, run_opn, hq, Bool.false_eq_true, ↓reduceIte, run_wr, run_pure]

open scoped Classical in
private lemma hmMain_init2_loop {n : ℕ} {H' : Market (Fin n)} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (S1 : HMSt) (c1 : ℕ)
    (hinL_s : S1.inL.size = n)
    (hY1 : S1.Y = Array.replicate (2 * n) none)
    (hYin1 : S1.Yin = Array.replicate (2 * n) none)
    (hR1 : S1.R = Array.replicate (2 * n) false)
    (hact1 : S1.active = #[]) (hblk1 : S1.blocked = #[])
    (hinQ_iff : ∀ a : Fin n, S1.inQ.getD a.val false = true ↔ a ∈ Qset H' X p)
    (hinL_spec : ∀ u < n, (S1.inL.getD u #[]).toList.Nodup ∧
      ∀ v, v ∈ (S1.inL.getD u #[]).toList ↔
        v < F.M ∧ F.gid.getD v 0 = u ∧ S1.inReg.getD v false = true) :
    let res := (forL (List.finRange n) S1 (hmInitYBody F X p)).run c1
    let S := res.1
    res.2 ≤ c1 + 7 * n ∧
    S.inQ = S1.inQ ∧ S.inReg = S1.inReg ∧ S.cnt = S1.cnt ∧
    S.rootN = S1.rootN ∧ S.vroot = S1.vroot ∧ S.inP = S1.inP ∧ S.blocked = #[] ∧
    S.Y.size = 2 * n ∧ S.Yin.size = 2 * n ∧ S.R.size = 2 * n ∧ S.inL.size = n ∧
    S.active.size ≤ n ∧
    (∀ x ∈ S.active.toList, x < n) ∧
    (∀ a : Fin n, a ∈ Qset H' X p → (X a).val ∈ S.active.toList) ∧
    (∀ a : Fin n, S.R.getD a.val true = false) ∧
    (∀ a : Fin n, S.R.getD (n + a.val) true = true ↔ a ∉ Qset H' X p) ∧
    (∀ a : Fin n, S.Y.getD (n + a.val) none = none) ∧
    (∀ a : Fin n, S.Y.getD a.val none = if a ∈ Qset H' X p then some (n + a.val) else some (X a).val) ∧
    (∀ b : Fin n, S.Yin.getD b.val none = if X.symm b ∉ Qset H' X p then some (X.symm b).val else none) ∧
    (∀ a : Fin n, S.Yin.getD (n + a.val) none = if a ∈ Qset H' X p then some a.val else none) ∧
    (∀ u < n, (S.inL.getD u #[]).toList.Nodup ∧
      ∀ e, e ∈ (S.inL.getD u #[]).toList ↔
        (e < F.M ∧ F.gid.getD e 0 = u ∧ S1.inReg.getD e false = true) ∨
        (u = p.val ∧ ∃ q : Fin n, q ∈ Qset H' X p ∧ e = F.M + q.val)) := by
  have hL := forL_ind (List.finRange n) S1 c1 (hmInitYBody F X p)
    (fun pre _ S c =>
      c ≤ c1 + 7 * pre.length ∧
      S.inQ = S1.inQ ∧ S.inReg = S1.inReg ∧ S.cnt = S1.cnt ∧
      S.rootN = S1.rootN ∧ S.vroot = S1.vroot ∧ S.inP = S1.inP ∧ S.blocked = #[] ∧
      S.Y.size = 2 * n ∧ S.Yin.size = 2 * n ∧ S.R.size = 2 * n ∧ S.inL.size = n ∧
      S.active.size ≤ pre.length ∧
      (∀ x ∈ S.active.toList, x < n) ∧
      (∀ a : Fin n, a.val < pre.length → a ∈ Qset H' X p → (X a).val ∈ S.active.toList) ∧
      (∀ a : Fin n, S.R.getD a.val true = false) ∧
      (∀ a : Fin n, S.R.getD (n + a.val) true = true ↔ a.val < pre.length ∧ a ∉ Qset H' X p) ∧
      (∀ a : Fin n, S.Y.getD (n + a.val) none = none) ∧
      (∀ a : Fin n, a.val < pre.length →
        S.Y.getD a.val none = if a ∈ Qset H' X p then some (n + a.val) else some (X a).val) ∧
      (∀ b : Fin n,
        S.Yin.getD b.val none =
          if (X.symm b).val < pre.length ∧ X.symm b ∉ Qset H' X p then some (X.symm b).val else none) ∧
      (∀ a : Fin n,
        S.Yin.getD (n + a.val) none =
          if a.val < pre.length ∧ a ∈ Qset H' X p then some a.val else none) ∧
      (∀ u < n, (S.inL.getD u #[]).toList.Nodup ∧
        ∀ e, e ∈ (S.inL.getD u #[]).toList ↔
          (e < F.M ∧ F.gid.getD e 0 = u ∧ S1.inReg.getD e false = true) ∨
          (u = p.val ∧ ∃ q : Fin n, q.val < pre.length ∧ q ∈ Qset H' X p ∧ e = F.M + q.val)))
    (by
      refine ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, hblk1,
        by simp [hY1], by simp [hYin1], by simp [hR1], hinL_s,
        by simp [hact1], fun _ h => by simp [hact1] at h,
        fun a ha => by simp at ha,
        fun a => by rw [hR1]; simp [Array.getD, show a.val < 2 * n by omega],
        fun a => by rw [hR1]; simp [Array.getD, show n + a.val < 2 * n by omega],
        fun a => by rw [hY1]; simp [Array.getD, show n + a.val < 2 * n by omega],
        fun a ha => by simp at ha,
        fun b => by rw [hYin1]; simp [Array.getD, show b.val < 2 * n by omega],
        fun a => by rw [hYin1]; simp [Array.getD, show n + a.val < 2 * n by omega],
        fun u hu => ⟨(hinL_spec u hu).1, fun e => by rw [(hinL_spec u hu).2 e]; simp⟩⟩)
    (fun pre a suf S c hpre hP => by
      obtain ⟨hpre_len, _⟩ := finRange_split hpre
      obtain ⟨hc, hinQ, hir, hcnt, hrn, hvr, hinP, hblk, hYs, hYins, hRs, hinLs,
        hact_sz, hact_lt, hact_cov, hRr, hRd, hYd, hYr, hYin_r, hYin_d, hinL_all⟩ := hP
      have hbody := hmInitY_body_spec F X p S a (c + 1)
      have hlen_app : (pre ++ [a]).length = a.val + 1 := by simp [hpre_len]
      by_cases haQ : a ∈ Qset H' X p
      · have hq : S.inQ.getD a.val false = true := by rw [hinQ]; exact (hinQ_iff a).mpr haQ
        rw [hbody.1 hq]
        refine ⟨by simp; omega, hinQ, hir, hcnt, hrn, hvr, hinP, hblk,
          by simp [hYs], by simp [hYins], hRs, by simp [hinLs],
          by simp; omega,
          fun x hx => by
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hact_lt x hx
            · exact (X a).isLt,
          fun b hb hbQ => by
            rw [Array.toList_push, List.mem_append, List.mem_singleton]
            by_cases hba : b = a
            · subst hba; exact Or.inr rfl
            · exact Or.inl (hact_cov b (by omega) hbQ),
          hRr,
          fun b => by
            rw [hRd b]; constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              have hne : b ≠ a := fun h => h2 (h ▸ haQ)
              exact ⟨by have := Fin.val_ne_of_ne hne; omega, h2⟩,
          fun b => by
            rw [getD_setIfInBounds]; have hne : n + b.val ≠ a.val := by omega
            simp only [hne, false_and, ↓reduceIte]; exact hYd b,
          fun b hb => by
            rw [getD_setIfInBounds]
            by_cases hba : b = a
            · subst b; simp [hYs, show a.val < 2 * n by omega, haQ]
            · have hne : b.val ≠ a.val := Fin.val_ne_of_ne hba
              simp only [hne, false_and, ↓reduceIte]; exact hYr b (by omega),
          fun b => by
            rw [getD_setIfInBounds]
            have hne : b.val ≠ n + a.val := by omega
            simp only [hne, false_and, ↓reduceIte, hYin_r b]
            by_cases hxa : X.symm b = a
            · rw [hxa]; simp [haQ]
            · have hne' : (X.symm b).val ≠ a.val := Fin.val_ne_of_ne hxa
              have hiff : ((X.symm b).val < pre.length ∧ X.symm b ∉ Qset H' X p) ↔
                  ((X.symm b).val < (pre ++ [a]).length ∧ X.symm b ∉ Qset H' X p) := by
                constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
              simp [hiff],
          fun b => by
            rw [getD_setIfInBounds]
            by_cases hba : b = a
            · subst b; simp [hYins, show n + a.val < 2 * n by omega, hlen_app, haQ]
            · have hne : n + b.val ≠ n + a.val := by have := Fin.val_ne_of_ne hba; omega
              simp only [hne, false_and, ↓reduceIte, hYin_d b]
              have hiff : (b.val < pre.length ∧ b ∈ Qset H' X p) ↔
                  (b.val < (pre ++ [a]).length ∧ b ∈ Qset H' X p) := by
                have := Fin.val_ne_of_ne hba; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
              simp [hiff],
          fun u hu => by
            rw [getD_modify]
            by_cases hup : u = p.val
            · subst hup
              simp only [hinLs, p.isLt, and_self, ↓reduceIte, Array.toList_push]
              obtain ⟨hnd, hiff⟩ := hinL_all p.val p.isLt
              refine ⟨?_, ?_⟩
              · rw [List.nodup_append]
                refine ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
                simp at hy; subst hy; subst hxy
                rcases (hiff (F.M + a.val)).mp hx with ⟨hlt, _⟩ | ⟨_, q, hq_lt, _, heq⟩
                · omega
                · omega
              · intro e
                rw [List.mem_append, List.mem_singleton, hiff e]
                constructor
                · rintro ((h1 | ⟨_, q, hq1, hq2, hq3⟩) | rfl)
                  · exact Or.inl h1
                  · exact Or.inr ⟨trivial, q, by omega, hq2, hq3⟩
                  · exact Or.inr ⟨trivial, a, by omega, haQ, rfl⟩
                · rintro (h1 | ⟨_, q, hq1, hq2, hq3⟩)
                  · exact Or.inl (Or.inl h1)
                  · by_cases hqa : q = a
                    · subst hqa; exact Or.inr hq3
                    · have := Fin.val_ne_of_ne hqa
                      exact Or.inl (Or.inr ⟨rfl, q, by omega, hq2, hq3⟩)
            · simp only [hup, false_and, ↓reduceIte]
              obtain ⟨hnd, hiff⟩ := hinL_all u hu
              exact ⟨hnd, fun e => by rw [hiff e]; simp [hup]⟩⟩
      · have hq : S.inQ.getD a.val false = false := by
          rw [hinQ]; exact Bool.eq_false_iff.mpr fun h => haQ ((hinQ_iff a).mp h)
        rw [hbody.2 hq]
        refine ⟨by simp; omega, hinQ, hir, hcnt, hrn, hvr, hinP, hblk,
          by simp [hYs], by simp [hYins], by simp [hRs], hinLs,
          by simp; omega, hact_lt,
          fun b hb hbQ => hact_cov b (by
            have hne : b ≠ a := fun h => haQ (h ▸ hbQ)
            have := Fin.val_ne_of_ne hne; omega) hbQ,
          fun b => by
            rw [getD_setIfInBounds]; have hne : b.val ≠ n + a.val := by omega
            simp only [hne, false_and, ↓reduceIte]; exact hRr b,
          fun b => by
            rw [getD_setIfInBounds]
            by_cases hba : b = a
            · subst b; simp [hRs, show n + a.val < 2 * n by omega, hlen_app, haQ]
            · have hne : n + b.val ≠ n + a.val := by have := Fin.val_ne_of_ne hba; omega
              simp only [hne, false_and, ↓reduceIte, hRd b]
              have := Fin.val_ne_of_ne hba
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩,
          fun b => by
            rw [getD_setIfInBounds]; have hne : n + b.val ≠ a.val := by omega
            simp only [hne, false_and, ↓reduceIte]; exact hYd b,
          fun b hb => by
            rw [getD_setIfInBounds]
            by_cases hba : b = a
            · subst b; simp [hYs, show a.val < 2 * n by omega, haQ]
            · have hne : b.val ≠ a.val := Fin.val_ne_of_ne hba
              simp only [hne, false_and, ↓reduceIte]; exact hYr b (by omega),
          fun b => by
            rw [getD_setIfInBounds]
            by_cases hbx : b = X a
            · subst b; simp [hYins, show (X a).val < 2 * n by omega, hlen_app, haQ]
            · have hne : b.val ≠ (X a).val := Fin.val_ne_of_ne hbx
              have hne' : (X.symm b).val ≠ a.val := Fin.val_ne_of_ne (fun h => hbx (by rw [← h, X.apply_symm_apply]))
              simp only [hne, false_and, ↓reduceIte, hYin_r b]
              have hiff : ((X.symm b).val < pre.length ∧ X.symm b ∉ Qset H' X p) ↔
                  ((X.symm b).val < (pre ++ [a]).length ∧ X.symm b ∉ Qset H' X p) := by
                constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
              simp [hiff],
          fun b => by
            rw [getD_setIfInBounds]
            have hne : n + b.val ≠ (X a).val := by omega
            simp only [hne, false_and, ↓reduceIte, hYin_d b]
            by_cases hba : b = a
            · subst hba; simp [haQ]
            · have := Fin.val_ne_of_ne hba
              have hiff : (b.val < pre.length ∧ b ∈ Qset H' X p) ↔
                  (b.val < (pre ++ [a]).length ∧ b ∈ Qset H' X p) := by
                constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
              simp [hiff],
          fun u hu => by
            obtain ⟨hnd, hiff⟩ := hinL_all u hu
            refine ⟨hnd, fun e => ?_⟩
            rw [hiff e]
            constructor
            · rintro (h1 | ⟨h1, q, hq1, hq2, hq3⟩)
              · exact Or.inl h1
              · exact Or.inr ⟨h1, q, by omega, hq2, hq3⟩
            · rintro (h1 | ⟨h1, q, hq1, hq2, hq3⟩)
              · exact Or.inl h1
              · have hne : q ≠ a := fun h => haQ (h ▸ hq2)
                have := Fin.val_ne_of_ne hne
                exact Or.inr ⟨h1, q, by omega, hq2, hq3⟩⟩)
  obtain ⟨hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := hL
  have hlen_fr : (List.finRange n).length = n := List.length_finRange
  refine ⟨by omega, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by omega, h13,
    fun a haQ => h14 a (by omega) haQ, h15,
    fun a => by rw [h16 a, hlen_fr]; simp [a.isLt], h17,
    fun a => h18 a (by omega),
    fun b => by rw [h19 b, hlen_fr]; simp [(X.symm b).isLt],
    fun a => by rw [h20 a, hlen_fr]; simp [a.isLt],
    fun u hu => ⟨(h21 u hu).1, fun e => by
      rw [(h21 u hu).2 e, hlen_fr]
      constructor
      · rintro (h | ⟨hu', q, _, hqQ, hqe⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hu', q, hqQ, hqe⟩
      · rintro (h | ⟨hu', q, hqQ, hqe⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hu', q, q.isLt, hqQ, hqe⟩⟩⟩

private lemma hmMain_init_spec_aux {n : ℕ} (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
    (X : Equiv.Perm (Fin n)) (F : Flat) (fuel c0 : ℕ)
    (hI : Represents I H) (hI' : Represents I' H') (hF : ValidFlat H I F)
    (hFeq : F = ((preprocess I).run 0).1)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (hfuel : F.M < fuel) :
    let pos0 := Array.replicate n 0
    let mem0 := Array.replicate n 0
    let mark0 := Array.replicate n 0
    let vis0 := Array.replicate F.M false
    let S0 : HMSt :=
      { inQ := Array.replicate n false, Y := Array.replicate (2 * n) none,
        Yin := Array.replicate (2 * n) none, R := Array.replicate (2 * n) false,
        inReg := Array.replicate F.M false, cnt := Array.replicate F.M 0,
        rootN := Array.replicate n none, vroot := Array.replicate n #[],
        inL := Array.replicate n #[], inP := Array.replicate n 0,
        active := #[], blocked := #[] }
    let prog : Prog HMSt := do
      let (_, _, _, _, S) ← forL (List.finRange n) (pos0, mem0, mark0, vis0, S0)
        fun (pos, mem, mark, vis, S) a => hmInitAgent I I' X p F fuel pos mem mark vis S a
      forL (List.finRange n) S (hmInitYBody F X p)
    let res := prog.run c0
    let S := res.1
    let s0 := hmInit X (Qset H' X p)
    let alive := (Finset.univ.filter (fun v : Fin F.M => S.inReg.getD v.val false = true)).card
    let unDum := (Finset.univ.filter (fun q : Fin n =>
      S.R.getD (n + q.val) true = false ∧ S.Y.getD (n + q.val) none = none)).card
    let notIrr := (Finset.univ.filter (fun u : Fin (2 * n) => S.R.getD u.val true = false)).card
    let remL := ∑ u : Fin n, ((S.inL.getD u.val #[]).size - S.inP.getD u.val 0)
    let unR := ∑ a ∈ Finset.univ.filter (fun a : Fin n => (S.rootN.getD a.val none).isNone),
      (S.vroot.getD a.val #[]).size
    let unS := ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
      S.inReg.getD v.val false = true ∨ S.rootN.getD (F.own.getD v.val 0) none = some v.val),
      (F.upF.getD v.val #[]).size
    let m0 := 3 * alive + 3 * unDum + 4 * notIrr + 2 * S.active.size + S.blocked.size
    let phi0 := 40 * m0 + 7 * remL + 5 * unR + 5 * unS + 4 * alive
    res.2 ≤ c0 + 8 * n + 60 * I.size ∧
    S.inQ.size = n ∧ S.Y.size = 2 * n ∧ S.Yin.size = 2 * n ∧ S.R.size = 2 * n ∧
    S.inReg.size = F.M ∧ S.cnt.size = F.M ∧ S.rootN.size = n ∧
    S.vroot.size = n ∧ S.inL.size = n ∧ S.inP.size = n ∧
    (∀ a : Fin n, S.inQ.getD a.val false = true ↔ a ∈ Qset H' X p) ∧
    (∀ a : Fin n, S.R.getD a.val true = true ↔ Sum.inl a ∈ s0.R) ∧
    (∀ a : Fin n, S.R.getD (n + a.val) true = true ↔
      ∀ h : a ∈ Qset H' X p, Sum.inr ⟨a, h⟩ ∈ s0.R) ∧
    (∀ x : Tilde (Qset H' X p), S.Y.getD (enc x) none = (s0.Y x).map enc) ∧
    (∀ a : Fin n, a ∉ Qset H' X p → S.Y.getD (n + a.val) none = none) ∧
    (∀ y : Tilde (Qset H' X p),
      (∀ x, S.Yin.getD (enc y) none = some (enc x) ↔ s0.Y x = some y) ∧
      (S.Yin.getD (enc y) none = none ↔ ∀ x, s0.Y x ≠ some y)) ∧
    (∀ a : Fin n, Sum.inl a ∉ s0.R →
      ∃ y, s0.Y (.inl a) = some y ∧
      ((S.rootN.getD a.val none = none ∧ tildeIota p y = p ∧
        (S.vroot.getD a.val #[]).toList.Nodup ∧
        (∀ v ∈ (S.vroot.getD a.val #[]).toList,
          v < F.M ∧ F.own.getD v 0 = a.val ∧ S.inReg.getD v false = true)) ∨
       (∃ r < F.M, S.rootN.getD a.val none = some r ∧
        F.own.getD r 0 = a.val ∧ F.gid.getD r 0 = (tildeIota p y).val ∧
        S.inReg.getD r false = false ∧ (a ≠ p → tildeIota p y ≠ p)))) ∧
    (∀ a : Fin n, Sum.inl a ∉ s0.R →
      ∀ y, s0.Y (.inl a) = some y →
      ∀ v < F.M, F.own.getD v 0 = a.val →
        ∀ b : Fin n, F.gid.getD v 0 = b.val →
          (S.inReg.getD v false = true ↔ H'.lt a (tildeIota p y) b)) ∧
    (∀ a : Fin n, Sum.inl a ∉ s0.R →
      ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
        let outs0 := match S.rootN.getD a.val none with
          | none => S.vroot.getD a.val #[]
          | some r => F.upF.getD r #[]
        S.cnt.getD v 0 =
          (if v ∈ outs0.toList then 1 else 0) +
          ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length ∧
        0 < S.cnt.getD v 0) ∧
    (∀ u : Fin n, ∀ e ∈ (S.inL.getD u.val #[]).toList,
      (e < F.M ∧ F.gid.getD e 0 = u.val) ∨
      (∃ q : Fin n, q ∈ Qset H' X p ∧ e = F.M + q.val ∧ u = p)) ∧
    (∀ u : Fin n, (S.inL.getD u.val #[]).toList.Nodup) ∧
    (∀ u : Fin n, S.inP.getD u.val 0 ≤ (S.inL.getD u.val #[]).size) ∧
    (∀ u : Fin n, ∀ v < F.M, F.gid.getD v 0 = u.val → S.inReg.getD v false = true →
      (∃ a : Fin n, F.own.getD v 0 = a.val ∧ Sum.inl a ∉ s0.R) →
      ∃ i < (S.inL.getD u.val #[]).size,
        S.inP.getD u.val 0 ≤ i ∧ (S.inL.getD u.val #[]).getD i 0 = v) ∧
    (∀ q : Fin n, (hq : q ∈ Qset H' X p) →
      Sum.inr ⟨q, hq⟩ ∉ s0.R → s0.Y (.inr ⟨q, hq⟩) = none →
      ∃ i < (S.inL.getD p.val #[]).size,
        S.inP.getD p.val 0 ≤ i ∧ (S.inL.getD p.val #[]).getD i 0 = F.M + q.val) ∧
    (∀ x ∈ S.active.toList, x < 2 * n) ∧
    (∀ x ∈ S.blocked.toList, x < 2 * n) ∧
    (∀ x : Tilde (Qset H' X p), x ∈ s0.U → x ∉ s0.V →
      enc x ∈ S.active.toList ∨ enc x ∈ S.blocked.toList) ∧
    (∀ x : Tilde (Qset H' X p), enc x ∈ S.blocked.toList →
      ∀ a, ¬ s0.Aug H' p a x) ∧
    m0 ≤ 3 * F.M + 13 * n ∧
    phi0 ≤ 680 * I.size := by
  let pos0 := Array.replicate n 0
  let mem0 := Array.replicate n 0
  let mark0 := Array.replicate n 0
  let vis0 := Array.replicate F.M false
  let S0 : HMSt :=
    { inQ := Array.replicate n false, Y := Array.replicate (2 * n) none,
      Yin := Array.replicate (2 * n) none, R := Array.replicate (2 * n) false,
      inReg := Array.replicate F.M false, cnt := Array.replicate F.M 0,
      rootN := Array.replicate n none, vroot := Array.replicate n #[],
      inL := Array.replicate n #[], inP := Array.replicate n 0,
      active := #[], blocked := #[] }
  have hp1 := hmMain_init1_spec hI hI' hF hFeq hX hH fuel c0 hfuel
  dsimp only at hp1
  obtain ⟨⟨p1, m1, mk1, v1, S1⟩, c1, hp1_eq⟩ : ∃ x y,
      (forL (List.finRange n) (pos0, mem0, mark0, vis0, S0)
        fun (pos, mem, mark, vis, S) a => hmInitAgent I I' X p F fuel pos mem mark vis S a).run c0 = (x, y) :=
    ⟨⟨_, _, _, _, _⟩, _, rfl⟩
  rw [hp1_eq] at hp1; dsimp only at hp1
  obtain ⟨hc1, hinQ_s, hrn_s, hvr_s, hir_s, hcnt_s, hinL_s, hY1, hYin1, hR1, hinP1, hact1, hblk1,
    hinQ_iff, huse_spec, hnuse_spec, hreg_spec, hcnt_spec, hinL_spec⟩ := hp1
  have hp2 := hmMain_init2_loop S1 c1 hinL_s hY1 hYin1 hR1 hact1 hblk1 hinQ_iff hinL_spec
  dsimp only at hp2
  obtain ⟨S2, c2, hp2_eq⟩ : ∃ x y, (forL (List.finRange n) S1 (hmInitYBody F X p)).run c1 = (x, y) := ⟨_, _, rfl⟩
  rw [hp2_eq] at hp2; dsimp only at hp2
  obtain ⟨hc2, hinQ, hir, hcnt, hrn, hvr, hinP, hblk, hYs, hYins, hRs, hinLs,
    hact_sz, hact_lt, hact_cov, hRr, hRd, hYd, hYr, hYin_r, hYin_d, hinL_all⟩ := hp2
  have hfull : (do
      let (_, _, _, _, S) ← forL (List.finRange n) (pos0, mem0, mark0, vis0, S0)
        fun (pos, mem, mark, vis, S) a => hmInitAgent I I' X p F fuel pos mem mark vis S a
      forL (List.finRange n) S (hmInitYBody F X p)).run c0 = (S2, c2) := by
    rw [run_bind, hp1_eq]; exact hp2_eq
  dsimp only
  rw [hfull]; dsimp only
  have hn_le_M : n ≤ F.M := card_le_M hI hF
  have hM_le_sz : F.M ≤ I.size := by have := hF.size_eq; omega
  have halive_le : (Finset.univ.filter (fun v : Fin F.M => S2.inReg.getD v.val false = true)).card ≤ F.M := by
    calc _ ≤ (Finset.univ : Finset (Fin F.M)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = F.M := by simp
  have hdum_le : (Finset.univ.filter (fun q : Fin n =>
      S2.R.getD (n + q.val) true = false ∧ S2.Y.getD (n + q.val) none = none)).card ≤ n := by
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hnotir_le : (Finset.univ.filter (fun u : Fin (2 * n) => S2.R.getD u.val true = false)).card ≤ 2 * n := by
    calc _ ≤ (Finset.univ : Finset (Fin (2 * n))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * n := by simp
  have hblk0 : S2.blocked.size = 0 := by rw [hblk]; rfl
  have hrem_le : ∑ u : Fin n, ((S2.inL.getD u.val #[]).size - S2.inP.getD u.val 0) ≤ F.M + n := by
    have h1 : ∀ u : Fin n, (S2.inL.getD u.val #[]).size ≤
        (Finset.univ.filter (fun v : Fin F.M => F.gid.getD v.val 0 = u.val)).card +
        if u = p then n else 0 := by
      intro u
      have hnd := (hinL_all u.val u.isLt).1
      let L := (S2.inL.getD u.val #[]).toList
      have hlen : (S2.inL.getD u.val #[]).size = L.toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd]; simp [L]
      rw [hlen]
      let A : Finset ℕ := (Finset.univ.filter (fun v : Fin F.M => F.gid.getD v.val 0 = u.val)).image Fin.val
      let B : Finset ℕ := if u = p then (Finset.univ : Finset (Fin n)).image (fun q => F.M + q.val) else ∅
      have hsub : L.toFinset ⊆ A ∪ B := by
        intro e he
        rw [List.mem_toFinset] at he
        rw [Finset.mem_union]
        rcases ((hinL_all u.val u.isLt).2 e).mp he with ⟨hlt, hgid, _⟩ | ⟨hup, q, _, hqe⟩
        · left; exact Finset.mem_image.mpr ⟨⟨e, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgid⟩, rfl⟩
        · right
          have hueq : u = p := Fin.ext hup
          simp only [B, hueq, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨q, hqe.symm⟩
      calc L.toFinset.card ≤ (A ∪ B).card := Finset.card_le_card hsub
        _ ≤ A.card + B.card := Finset.card_union_le A B
        _ ≤ (Finset.univ.filter (fun v : Fin F.M => F.gid.getD v.val 0 = u.val)).card +
            (if u = p then n else 0) := by
          have hA : A.card ≤ (Finset.univ.filter (fun v : Fin F.M => F.gid.getD v.val 0 = u.val)).card :=
            Finset.card_image_le
          have hB : B.card ≤ if u = p then n else 0 := by
            simp only [B]; split_ifs
            · calc ((Finset.univ : Finset (Fin n)).image _).card ≤ (Finset.univ : Finset (Fin n)).card :=
                    Finset.card_image_le
                _ = n := by simp
            · simp
          omega
    have hsum_part : ∑ u : Fin n, (Finset.univ.filter (fun v : Fin F.M => F.gid.getD v.val 0 = u.val)).card = F.M := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin F.M => (⟨F.gid.getD v.val 0, node_gid_lt hF v.isLt⟩ : Fin n))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      refine (Finset.sum_congr rfl fun u _ => ?_).trans hcard.symm
      exact congrArg Finset.card (by ext v; simp [Fin.ext_iff])
    calc ∑ u : Fin n, ((S2.inL.getD u.val #[]).size - S2.inP.getD u.val 0)
        ≤ ∑ u : Fin n, (S2.inL.getD u.val #[]).size := Finset.sum_le_sum fun u _ => Nat.sub_le _ _
      _ ≤ ∑ u : Fin n, ((Finset.univ.filter (fun v : Fin F.M => F.gid.getD v.val 0 = u.val)).card +
            if u = p then n else 0) := Finset.sum_le_sum fun u _ => h1 u
      _ = (∑ u : Fin n, (Finset.univ.filter (fun v : Fin F.M => F.gid.getD v.val 0 = u.val)).card) +
          ∑ u : Fin n, (if u = p then n else 0) := Finset.sum_add_distrib
      _ = F.M + n := by rw [hsum_part, Finset.sum_ite_eq' Finset.univ p (fun _ => n)]; simp
  have hunR_le : ∑ a ∈ Finset.univ.filter (fun a : Fin n => (S2.rootN.getD a.val none).isNone),
      (S2.vroot.getD a.val #[]).size ≤ F.M := by
    have h1 : ∀ a : Fin n, (S2.rootN.getD a.val none).isNone →
        (S2.vroot.getD a.val #[]).size ≤
        (Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val)).card := by
      intro a ha
      rw [hrn] at ha; rw [hvr]
      by_cases huse : a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)
      · obtain ⟨_, hnd, hiff⟩ := huse_spec a huse
        have hlen : (S1.vroot.getD a.val #[]).size = (S1.vroot.getD a.val #[]).toList.toFinset.card := by
          rw [List.toFinset_card_of_nodup hnd]; simp
        rw [hlen]
        have hsub : (S1.vroot.getD a.val #[]).toList.toFinset ⊆
            (Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val)).image Fin.val := by
          intro v hv
          rw [List.mem_toFinset] at hv
          obtain ⟨hv_lt, hv_own, _⟩ := (hiff v).mp hv
          exact Finset.mem_image.mpr ⟨⟨v, hv_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_own⟩, rfl⟩
        calc (S1.vroot.getD a.val #[]).toList.toFinset.card
            ≤ ((Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val)).image Fin.val).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val)).card := Finset.card_image_le
      · obtain ⟨_, _, hrn_a, _, _, _⟩ := hnuse_spec a huse
        rw [hrn_a] at ha; simp at ha
    have hsum_part : ∑ a : Fin n, (Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val)).card = F.M := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin F.M => (⟨F.own.getD v.val 0, node_own_lt hF v.isLt⟩ : Fin n))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      refine (Finset.sum_congr rfl fun a _ => ?_).trans hcard.symm
      exact congrArg Finset.card (by ext v; simp [Fin.ext_iff])
    calc _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => (S2.rootN.getD a.val none).isNone),
            (Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val)).card :=
          Finset.sum_le_sum fun a ha => h1 a (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a : Fin n, (Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = F.M := hsum_part
  have hunS_le : ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
      S2.inReg.getD v.val false = true ∨ S2.rootN.getD (F.own.getD v.val 0) none = some v.val),
      (F.upF.getD v.val #[]).size ≤ I.size := by
    calc _ ≤ ∑ v : Fin F.M, (F.upF.getD v.val #[]).size := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ I.size := by have := hF.size_eq; omega
  refine ⟨by omega,
    by rw [hinQ]; exact hinQ_s, hYs, hYins, hRs, by rw [hir]; exact hir_s,
    by rw [hcnt]; exact hcnt_s, by rw [hrn]; exact hrn_s, by rw [hvr]; exact hvr_s,
    hinLs, by rw [hinP, hinP1]; simp,
    fun a => by rw [hinQ]; exact hinQ_iff a,
    fun a => by simp [hmInit, hRr a],
    fun a => by rw [hRd a]; simp [hmInit],
    fun x => by
      cases x with
      | inl a =>
        simp only [enc, Sum.elim_inl, hYr a, hmInit]
        split_ifs <;> rfl
      | inr q =>
        simp only [enc, Sum.elim_inr, hmInit, Option.map_none, hYd q.1],
    fun a _ => hYd a,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · intro y
    cases y with
    | inl b =>
      simp only [enc, Sum.elim_inl, hYin_r b]
      constructor
      · intro x
        by_cases hq : X.symm b ∈ Qset H' X p
        · simp only [hq, not_true_eq_false, ↓reduceIte, reduceCtorEq, false_iff]
          cases x with
          | inl a =>
            simp only [hmInit]
            split_ifs with haQ
            · simp
            · intro h; injection h with h'; injection h' with hxa
              exact haQ (by rw [← X.symm_apply_apply a, hxa]; exact hq)
          | inr q => simp [hmInit]
        · simp only [hq, not_false_eq_true, ↓reduceIte, Option.some.injEq]
          constructor
          · intro heq
            have hx : x = .inl (X.symm b) := enc_inj heq.symm
            subst hx; simp [hmInit, hq]
          · intro hYx
            cases x with
            | inl a =>
              simp only [hmInit] at hYx
              split_ifs at hYx with haQ
              · cases hYx
              · injection hYx with h'; injection h' with hxa
                have ha_eq : a = X.symm b := by rw [← hxa, X.symm_apply_apply]
                rw [ha_eq]; rfl
            | inr q => simp [hmInit] at hYx
      · by_cases hq : X.symm b ∈ Qset H' X p
        · simp only [hq, not_true_eq_false, ↓reduceIte, true_iff]
          intro x hYx
          cases x with
          | inl a =>
            simp only [hmInit] at hYx
            split_ifs at hYx with haQ
            · cases hYx
            · injection hYx with h'; injection h' with hxa
              exact haQ (by rw [← X.symm_apply_apply a, hxa]; exact hq)
          | inr q => simp [hmInit] at hYx
        · simp only [hq, not_false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_ne_iff]
          exact ⟨.inl (X.symm b), by simp [hmInit, hq]⟩
    | inr q =>
      simp only [enc, Sum.elim_inr, hYin_d q.1, q.2, ↓reduceIte]
      constructor
      · intro x
        simp only [Option.some.injEq]
        constructor
        · intro heq
          have hx : x = .inl q.1 := enc_inj heq.symm
          subst hx; simp [hmInit, q.2]
        · intro hYx
          cases x with
          | inl a =>
            simp only [hmInit] at hYx
            split_ifs at hYx with haQ
            · injection hYx with h'; injection h' with hqa
              have : a = q.1 := congrArg Subtype.val hqa
              rw [this]; rfl
            · cases hYx
          | inr q' => simp [hmInit] at hYx
      · simp only [reduceCtorEq, false_iff, not_forall, not_ne_iff]
        exact ⟨.inl q.1, by simp [hmInit, q.2]⟩
  · intro a _
    by_cases huse : a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)
    · obtain ⟨hrn_a, hvr_nd, hvr_iff⟩ := huse_spec a huse
      by_cases haQ : a ∈ Qset H' X p
      · refine ⟨.inr ⟨a, haQ⟩, by simp [hmInit, haQ], Or.inl ⟨by rw [hrn]; exact hrn_a, rfl,
          by rw [hvr]; exact hvr_nd, fun v hv => ?_⟩⟩
        rw [hvr] at hv
        obtain ⟨hv_lt, hv_own, hgv_lt, hgv_up⟩ := (hvr_iff v).mp hv
        have hlt' : H'.lt a p ⟨F.gid.getD v 0, hgv_lt⟩ := (((hI' a).2.2.1 p _).mp hgv_up).2.1
        exact ⟨hv_lt, hv_own, by rw [hir]; exact (hreg_spec a v hv_lt hv_own _ rfl).mpr (Or.inl ⟨huse, hlt'⟩)⟩
      · have hxp : X a = p := (huse.resolve_left haQ).1
        refine ⟨.inl (X a), by simp [hmInit, haQ], Or.inl ⟨by rw [hrn]; exact hrn_a, hxp,
          by rw [hvr]; exact hvr_nd, fun v hv => ?_⟩⟩
        rw [hvr] at hv
        obtain ⟨hv_lt, hv_own, hgv_lt, hgv_up⟩ := (hvr_iff v).mp hv
        have hlt' : H'.lt a p ⟨F.gid.getD v 0, hgv_lt⟩ := (((hI' a).2.2.1 p _).mp hgv_up).2.1
        exact ⟨hv_lt, hv_own, by rw [hir]; exact (hreg_spec a v hv_lt hv_own _ rfl).mpr (Or.inl ⟨huse, hlt'⟩)⟩
    · have haQ : a ∉ Qset H' X p := fun h => huse (Or.inl h)
      obtain ⟨x0, hx0_lt, hrn_a, hx0_own, hx0_gid, _⟩ := hnuse_spec a huse
      refine ⟨.inl (X a), by simp [hmInit, haQ], Or.inr ⟨x0, hx0_lt, by rw [hrn]; exact hrn_a,
        hx0_own, hx0_gid, ?_, fun hap hxp => huse (Or.inr ⟨hxp, hap⟩)⟩⟩
      rw [hir]
      exact Bool.eq_false_iff.mpr fun ht => by
        rcases (hreg_spec a x0 hx0_lt hx0_own (X a) hx0_gid).mp ht with ⟨h, _⟩ | ⟨_, h⟩
        · exact huse h
        · exact (H'.isStrictOrder a).irrefl (X a) h
  · intro a _ y hYa v hv hvo b hgb
    rw [hir, hreg_spec a v hv hvo b hgb]
    by_cases haQ : a ∈ Qset H' X p
    · simp only [hmInit, haQ, ↓reduceDIte, Option.some.injEq] at hYa
      subst hYa
      have huse : a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p) := Or.inl haQ
      simp [tildeIota, huse]
    · simp only [hmInit, haQ, ↓reduceDIte, Option.some.injEq] at hYa
      subst hYa
      by_cases huse : a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)
      · have hxp : X a = p := (huse.resolve_left haQ).1
        simp only [tildeIota, huse, true_and, not_true_eq_false, false_and, or_false]
        rw [hxp]
      · simp [tildeIota, huse]
  · intro a _ v hv hvo hirv
    rw [hir] at hirv
    rw [hcnt, hrn, hvr, hir]
    refine ⟨hcnt_spec a v hv hvo hirv, hmInit_cnt_pos hI hI' hF hX hH a S1
      (fun h => ⟨(huse_spec a h).1, (huse_spec a h).2.2⟩)
      (fun h => let ⟨x0, h1, h2, h3, h4, _⟩ := hnuse_spec a h; ⟨x0, h1, h2, h3, h4⟩)
      (hreg_spec a) (hcnt_spec a) v hv hvo hirv⟩
  · intro u e he
    rcases ((hinL_all u.val u.isLt).2 e).mp he with ⟨h1, h2, _⟩ | ⟨hup, q, hqQ, hqe⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨q, hqQ, hqe, Fin.ext hup⟩
  · intro u; exact (hinL_all u.val u.isLt).1
  · intro u; rw [hinP, hinP1]; simp [Array.getD, u.isLt]
  · intro u v hv hgv hirv _
    rw [hir] at hirv
    have hv_mem : v ∈ (S2.inL.getD u.val #[]).toList :=
      ((hinL_all u.val u.isLt).2 v).mpr (Or.inl ⟨hv, hgv, hirv⟩)
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv_mem
    have hi_sz : i < (S2.inL.getD u.val #[]).size := by simpa using hi
    refine ⟨i, hi_sz, by rw [hinP, hinP1]; simp [Array.getD, u.isLt], ?_⟩
    simp only [Array.getD, hi_sz, ↓reduceDIte]; exact hget
  · intro q hq _ _
    have hmem : F.M + q.val ∈ (S2.inL.getD p.val #[]).toList :=
      ((hinL_all p.val p.isLt).2 (F.M + q.val)).mpr (Or.inr ⟨rfl, q, hq, rfl⟩)
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hi_sz : i < (S2.inL.getD p.val #[]).size := by simpa using hi
    refine ⟨i, hi_sz, by rw [hinP, hinP1]; simp [Array.getD, p.isLt], ?_⟩
    simp only [Array.getD, hi_sz, ↓reduceDIte]; exact hget
  · intro x hx; have := hact_lt x hx; omega
  · intro x hx; rw [hblk] at hx; simp at hx
  · intro x hxU _
    cases x with
    | inr q =>
      exfalso; exact hxU.2 (.inl q.1) (by simp [hmInit, q.2])
    | inl b =>
      left
      have hq : X.symm b ∈ Qset H' X p := by
        by_contra hnq
        exact hxU.2 (.inl (X.symm b)) (by simp [hmInit, hnq])
      have hmem := hact_cov (X.symm b) hq
      simpa [enc] using hmem
  · intro x hx; rw [hblk] at hx; simp at hx

end HMMainInitProof

theorem solution :
    ∀ (n : ℕ) (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
      (X : Equiv.Perm (Fin n)) (fuel c0 : ℕ),
      Represents I H → Represents I' H' → H.IsCore X → IsPImprovement p H H' →
      let F := ((preprocess I).run 0).1
      F.M < fuel →
      let pos0 := Array.replicate n 0
      let mem0 := Array.replicate n 0
      let mark0 := Array.replicate n 0
      let vis0 := Array.replicate F.M false
      let S0 : HMSt :=
        { inQ := Array.replicate n false, Y := Array.replicate (2 * n) none,
          Yin := Array.replicate (2 * n) none, R := Array.replicate (2 * n) false,
          inReg := Array.replicate F.M false, cnt := Array.replicate F.M 0,
          rootN := Array.replicate n none, vroot := Array.replicate n #[],
          inL := Array.replicate n #[], inP := Array.replicate n 0,
          active := #[], blocked := #[] }
      let prog : Prog HMSt := do
        let (_, _, _, _, S) ← forL (List.finRange n) (pos0, mem0, mark0, vis0, S0)
          fun (pos, mem, mark, vis, S) a => hmInitAgent I I' X p F fuel pos mem mark vis S a
        forL (List.finRange n) S fun S a => do
          let q ← rd S.inQ a.val false
          let xa ← opn 1 (X a).val
          if q then
            let Y ← wr S.Y a.val (some (n + a.val))
            let Yin ← wr S.Yin (n + a.val) (some a.val)
            let active ← push S.active xa
            let inL ← pushAt S.inL p.val (F.M + a.val)
            pure { S with Y := Y, Yin := Yin, active := active, inL := inL }
          else
            let Y ← wr S.Y a.val (some xa)
            let Yin ← wr S.Yin xa (some a.val)
            let R ← wr S.R (n + a.val) true
            pure { S with Y := Y, Yin := Yin, R := R }
      let res := prog.run c0
      let S := res.1
      let s0 := hmInit X (Qset H' X p)
      let enc : Tilde (Qset H' X p) → ℕ := Sum.elim Fin.val (fun q => n + q.1.val)
      let alive := (Finset.univ.filter (fun v : Fin F.M => S.inReg.getD v.val false = true)).card
      let unDum := (Finset.univ.filter (fun q : Fin n =>
        S.R.getD (n + q.val) true = false ∧ S.Y.getD (n + q.val) none = none)).card
      let notIrr := (Finset.univ.filter (fun u : Fin (2 * n) => S.R.getD u.val true = false)).card
      let remL := ∑ u : Fin n, ((S.inL.getD u.val #[]).size - S.inP.getD u.val 0)
      let unR := ∑ a ∈ Finset.univ.filter (fun a : Fin n => (S.rootN.getD a.val none).isNone),
        (S.vroot.getD a.val #[]).size
      let unS := ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
        S.inReg.getD v.val false = true ∨ S.rootN.getD (F.own.getD v.val 0) none = some v.val),
        (F.upF.getD v.val #[]).size
      let m0 := 3 * alive + 3 * unDum + 4 * notIrr + 2 * S.active.size + S.blocked.size
      let phi0 := 40 * m0 + 7 * remL + 5 * unR + 5 * unS + 4 * alive
      res.2 ≤ c0 + 8 * n + 60 * I.size ∧
      S.inQ.size = n ∧ S.Y.size = 2 * n ∧ S.Yin.size = 2 * n ∧ S.R.size = 2 * n ∧
      S.inReg.size = F.M ∧ S.cnt.size = F.M ∧ S.rootN.size = n ∧
      S.vroot.size = n ∧ S.inL.size = n ∧ S.inP.size = n ∧
      (∀ a : Fin n, S.inQ.getD a.val false = true ↔ a ∈ Qset H' X p) ∧
      (∀ a : Fin n, S.R.getD a.val true = true ↔ Sum.inl a ∈ s0.R) ∧
      (∀ a : Fin n, S.R.getD (n + a.val) true = true ↔
        ∀ h : a ∈ Qset H' X p, Sum.inr ⟨a, h⟩ ∈ s0.R) ∧
      (∀ x : Tilde (Qset H' X p), S.Y.getD (enc x) none = (s0.Y x).map enc) ∧
      (∀ a : Fin n, a ∉ Qset H' X p → S.Y.getD (n + a.val) none = none) ∧
      (∀ y : Tilde (Qset H' X p),
        (∀ x, S.Yin.getD (enc y) none = some (enc x) ↔ s0.Y x = some y) ∧
        (S.Yin.getD (enc y) none = none ↔ ∀ x, s0.Y x ≠ some y)) ∧
      (∀ a : Fin n, Sum.inl a ∉ s0.R →
        ∃ y, s0.Y (.inl a) = some y ∧
        ((S.rootN.getD a.val none = none ∧ tildeIota p y = p ∧
          (S.vroot.getD a.val #[]).toList.Nodup ∧
          (∀ v ∈ (S.vroot.getD a.val #[]).toList,
            v < F.M ∧ F.own.getD v 0 = a.val ∧ S.inReg.getD v false = true)) ∨
         (∃ r < F.M, S.rootN.getD a.val none = some r ∧
          F.own.getD r 0 = a.val ∧ F.gid.getD r 0 = (tildeIota p y).val ∧
          S.inReg.getD r false = false ∧ (a ≠ p → tildeIota p y ≠ p)))) ∧
      (∀ a : Fin n, Sum.inl a ∉ s0.R →
        ∀ y, s0.Y (.inl a) = some y →
        ∀ v < F.M, F.own.getD v 0 = a.val →
          ∀ b : Fin n, F.gid.getD v 0 = b.val →
            (S.inReg.getD v false = true ↔ H'.lt a (tildeIota p y) b)) ∧
      (∀ a : Fin n, Sum.inl a ∉ s0.R →
        ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
          let outs0 := match S.rootN.getD a.val none with
            | none => S.vroot.getD a.val #[]
            | some r => F.upF.getD r #[]
          S.cnt.getD v 0 =
            (if v ∈ outs0.toList then 1 else 0) +
            ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length ∧
          0 < S.cnt.getD v 0) ∧
      (∀ u : Fin n, ∀ e ∈ (S.inL.getD u.val #[]).toList,
        (e < F.M ∧ F.gid.getD e 0 = u.val) ∨
        (∃ q : Fin n, q ∈ Qset H' X p ∧ e = F.M + q.val ∧ u = p)) ∧
      (∀ u : Fin n, (S.inL.getD u.val #[]).toList.Nodup) ∧
      (∀ u : Fin n, S.inP.getD u.val 0 ≤ (S.inL.getD u.val #[]).size) ∧
      (∀ u : Fin n, ∀ v < F.M, F.gid.getD v 0 = u.val → S.inReg.getD v false = true →
        (∃ a : Fin n, F.own.getD v 0 = a.val ∧ Sum.inl a ∉ s0.R) →
        ∃ i < (S.inL.getD u.val #[]).size,
          S.inP.getD u.val 0 ≤ i ∧ (S.inL.getD u.val #[]).getD i 0 = v) ∧
      (∀ q : Fin n, (hq : q ∈ Qset H' X p) →
        Sum.inr ⟨q, hq⟩ ∉ s0.R → s0.Y (.inr ⟨q, hq⟩) = none →
        ∃ i < (S.inL.getD p.val #[]).size,
          S.inP.getD p.val 0 ≤ i ∧ (S.inL.getD p.val #[]).getD i 0 = F.M + q.val) ∧
      (∀ x ∈ S.active.toList, x < 2 * n) ∧
      (∀ x ∈ S.blocked.toList, x < 2 * n) ∧
      (∀ x : Tilde (Qset H' X p), x ∈ s0.U → x ∉ s0.V →
        enc x ∈ S.active.toList ∨ enc x ∈ S.blocked.toList) ∧
      (∀ x : Tilde (Qset H' X p), enc x ∈ S.blocked.toList →
        ∀ a, ¬ s0.Aug H' p a x) ∧
      m0 ≤ 3 * F.M + 13 * n ∧
      phi0 ≤ 680 * I.size := by
  intro n H H' I I' p X fuel c0 hI hI' hX hH
  exact HMMainInitProof.hmMain_init_spec_aux H H' I I' p X ((preprocess I).run 0).1 fuel c0
    hI hI' (HMMainInitProof.validFlat_of_preprocess0 H I hI) rfl hX hH
