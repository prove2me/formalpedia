-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.text_group_visit
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:48:30.144174+00:00
-- url     : https://prove2.me/submissions/b160b483-07bf-4e6b-9784-70aa3b391545

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Theorems.hex_20.hex_60.Thm_ExactPatternStream_ImplementationProof_learnPattern_correct

/- Stage.Run -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

variable {w : ℕ} (Q : Program) (ω : ℕ → BitVec w)

theorem run_add (c : Config w) (a b : ℕ) : run Q ω c (a+b) = run Q ω (run Q ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

end ExactPatternStream.MachineProof
end

/- Stage.Assembler -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem Reach.trans {w : ℕ} {Q : Program} {ω : ℕ → BitVec w} {a b c : Config w}
    (h : Reach Q ω a b) (k : Reach Q ω b c) : Reach Q ω a c := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v, run_add Q ω a u v⟩

end ExactPatternStream.MachineProof
end

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem lemma92HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := lemma92HierarchySize_padCount_le c (x - prev)
    omega

private theorem lemma92HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := lemma92HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

private theorem lemma92HierarchySize_run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := lemma92HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := lemma92HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

private theorem lemma92HierarchySize_cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
    g * (max 1 q) ^ 3  ≤  (max 1 p) ^ 3 := by
  have hm : g * max 1 q  ≤  2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8  ≤  g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _  ≤  (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _  ≤  g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private theorem lemma92HierarchySize_groupProduct_single (l : Level) : lemma92HierarchySize_groupProduct [l] = 1 := by
  simp [lemma92HierarchySize_groupProduct, topIndex]

private theorem lemma92HierarchySize_groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    lemma92HierarchySize_groupProduct (l :: B) = (l.c + 2) * lemma92HierarchySize_groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [lemma92HierarchySize_groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem lemma92HierarchySize_groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    lemma92HierarchySize_groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [lemma92HierarchySize_groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply lemma92HierarchySize_cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv

theorem group_sizes_product (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (∏ i ∈ Finset.range (topIndex B), ((lvl B i).c+2)) ≤ (P.length+1)^3 := by
  have hb := lemma92HierarchySize_groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  simpa [lemma92HierarchySize_groupProduct,build,Nat.max_eq_right] using hb

end ExactPatternStream.ResidualProof
end

/- Stage.WeightBudget -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream
open ResidualProof

theorem cost_zero (B : List Level) : cost B 0=0 := by simp [cost]

theorem cost_tail (L : Level) (B : List Level) (j : ℕ) :
    cost (L::B) (j+1)=Nat.clog 2 (L.c+2)+cost B j := by
  rw [cost,Finset.sum_range_succ']
  simp [cost,lvl,List.getD,Nat.add_comm]

private theorem lemma92WeightBudget_ceil_power (g : ℕ) (hg : 2≤ g) : 2^Nat.clog 2 g ≤ g^2 := by
  have hp := Nat.clog_pos (by decide : 1<2) (show 1< g by omega)
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1< g by omega)
  have he : (Nat.clog 2 g).pred+1=Nat.clog 2 g := Nat.succ_pred_eq_of_pos hp
  calc
    _ = 2^(Nat.clog 2 g).pred*2 := by rw [← pow_succ,he]
    _ ≤ g*2 := Nat.mul_le_mul_right _ h.le
    _ ≤ g^2 := by nlinarith

theorem cost_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    cost (seededBuild P T ω) j ≤ bigL σ P.length := by
  let F := seededF ω
  let B := seededBuild P T ω
  let g (i : ℕ) := (lvl B i).c+2
  have hg : (∏ i ∈ Finset.range (topIndex B), g i) ≤ (P.length+1)^3 := by
    simpa [g,B,seededBuild,F,rawStr] using (group_sizes_product F (rawStr P) (rawStr T))
  have hprefix : (∏ i ∈ Finset.range j, g i) ≤ ∏ i ∈ Finset.range (topIndex B), g i :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hj) (fun i _ _ => by dsimp [g]; omega)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  let q := Nat.clog 2 (P.length+σ)
  have hm2 : P.length+1≤2^q := (Nat.add_le_add_left hσ _).trans (Nat.le_pow_clog (by decide) _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2 ^ cost B j = ∏ i ∈ Finset.range j, (2:ℕ)^Nat.clog 2 (g i) :=
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ i ∈ Finset.range j, g i ^ 2 :=
      Finset.prod_le_prod' (fun i _ => lemma92WeightBudget_ceil_power _ (by dsimp [g]; omega))
    _ = (∏ i ∈ Finset.range j, g i)^2 := Finset.prod_pow _ _ _
    _ ≤ ((P.length+1)^3)^2 := Nat.pow_le_pow_left (hprefix.trans hg) _
    _ ≤ ((2^q)^3)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm2 _) _
    _ = 2^(q*6) := by rw [← pow_mul,← pow_mul]
    _ ≤ 2^bigL σ P.length := Nat.pow_le_pow_right (by decide) (by dsimp [q,bigL]; omega)

end ExactPatternStream.WeightProof
end

/- Stage.CounterEstimates -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem lemma92CounterEstimates_rounds (k t : ℕ) (zs : List (ℕ×ℕ)) (hlen : zs.length=2^t)
    (hv : ∀ z∈zs, IsCounter k z) :
    ∃ z, (mergePairs k)^[t] zs = [z] ∧ IsCounter k z ∧ val z≤(zs.map val).sum ∧
      ((zs.map val).sum:ℝ) ≤ Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ) := by
  induction t generalizing zs with
  | zero =>
    have hh : zs.length=1 := by simpa using hlen
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hh
    exact ⟨z, rfl, hv _ (by simp),by simp,by simp⟩
  | succ t ih =>
    have hs := merge_spec k zs hv
    have hl : (mergePairs k zs).length=2^t := by rw [merge_len,hlen,pow_succ]; omega
    obtain ⟨z,hz,hv',hlo,hup⟩ := ih _ hl hs.1
    refine ⟨z,?_,hv',hlo.trans hs.2.1,?_⟩
    · simpa only [Function.iterate_succ_apply] using hz
    calc
      _ ≤ _ := hs.2.2
      _ ≤ Real.exp ((2:ℝ)⁻¹^k)*(Real.exp ((t:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) :=
        mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc,← Real.exp_add]; push_cast; ring_nf

theorem sum_spec (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z) :
    IsCounter k (sumK k zs) ∧ val (sumK k zs)≤(zs.map val).sum ∧
    ((zs.map val).sum:ℝ) ≤ Real.exp ((Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k) * (val (sumK k zs):ℝ) := by
  let t := Nat.clog 2 zs.length
  let padded := zs ++ List.replicate (2^t-zs.length) (0,0)
  have hl : padded.length=2^t := by
    have := Nat.le_pow_clog (by decide : 1<2) zs.length
    simp [padded]; dsimp [t]; omega
  have hv' : ∀ z∈padded, IsCounter k z := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hv _ h
    · have he := (List.mem_replicate.mp h).2
      subst z
      simp [IsCounter]
  obtain ⟨z,he,h1,h2,h3⟩ := lemma92CounterEstimates_rounds k t padded hl hv'
  have hout : sumK k zs=z := by unfold sumK; change ((mergePairs k)^[t] padded).headD _ = _; simp [he]
  have hs : (padded.map val).sum=(zs.map val).sum := by simp [padded,val]
  rw [hout]
  exact ⟨h1,hs ▸ h2,hs ▸ h3⟩

theorem sum_propagation (k : ℕ) (zs : List (ℕ×ℕ)) (hv : ∀ z∈zs, IsCounter k z)
    (xs : List ℝ) (θ : ℝ)
    (hh : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp θ*(val z:ℝ)) zs xs) :
    (val (sumK k zs):ℝ)≤ xs.sum ∧
    xs.sum ≤ Real.exp (θ+(Nat.clog 2 zs.length:ℝ)*(2:ℝ)⁻¹^k)*(val (sumK k zs):ℝ) := by
  obtain ⟨_,hlo,hup⟩ := sum_spec k zs hv
  have aux {ys : List (ℕ×ℕ)} {ws : List ℝ}
      (h : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp θ*(val z:ℝ)) ys ws) :
      ((ys.map val).sum:ℝ)≤ ws.sum ∧ ws.sum≤ Real.exp θ*((ys.map val).sum:ℝ) := by
    induction h with
    | nil => simp
    | cons hab _ ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact ⟨add_le_add hab.1 ih.1,add_le_add hab.2 ih.2⟩
  obtain ⟨hl,hh'⟩ := aux hh
  refine ⟨le_trans (by exact_mod_cast hlo) hl,?_⟩
  rw [Real.exp_add, mul_assoc]
  exact hh'.trans (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le)

end ExactPatternStream.CounterProof
end

/- Stage.StreamingTrigger -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

private theorem lemma92StreamingTrigger_suffix_succ (u a : Label) (first : Bool) (S : List Label) (k : ℕ) :
    ActiveSuffix u first (S++[a]) (k+1) ↔ a=u ∧ ActiveSuffix u first S k := by
  have rep : List.replicate (k+1) u=List.replicate k u++[u] := List.replicate_succ'
  constructor
  · rintro ⟨U,he,hb⟩
    rw [rep,←List.append_assoc] at he
    have endp:=congrArg List.getLast? he
    have hu : a=u := by simpa using endp
    subst a
    exact ⟨rfl,U,List.append_cancel_right he,hb⟩
  · rintro ⟨rfl,U,he,hb⟩
    exact ⟨U,by rw [rep,←List.append_assoc,he],hb⟩

private theorem lemma92StreamingTrigger_eligible_succ (u a : Label) (c k : ℕ) (q : TriggerState c) (h : k < c) :
    eligible u (triggerRead u c q a) (k+1) ↔ a=u ∧ eligible u q k := by
  by_cases e : a=u
  · subst a
    change _ ↔ u=u ∧ _
    simp only [eligible,triggerRead,if_pos rfl,true_and]
    have hle : k+1 ≤ min (q.1.val+1) (c+1) ↔ k≤ q.1.val := by omega
    have hlt : k+1 < min (q.1.val+1) (c+1) ↔ k < q.1.val := by omega
    change (k+1 ≤ min (q.1.val+1) (c+1) ∧ (if k+1 < min (q.1.val+1) (c+1) then _ else _)=true) ↔ _
    by_cases small : k < q.1.val
    · simp [h,h.le,hle,small,hlt.mpr small]
    · simp [h,h.le,hle,small,mt hlt.mp small]
  · simp [eligible,triggerRead,e]

theorem trigger_suffix (u : Label) (c : ℕ) (first : Bool) (S : List Label) :
    ∀ k ≤ c, eligible u (S.foldl (triggerRead u c) (triggerStart c first)) k ↔ ActiveSuffix u first S k := by
  induction S using List.reverseRecOn with
  | nil =>
    intro k hk; cases k <;> simp [eligible,triggerStart,ActiveSuffix,boundary]
  | append_singleton S a ih =>
    intro k hk
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases k with
    | zero =>
      have act : ActiveSuffix u first (S++[a]) 0 ↔ alphaOf a=true := by simp [ActiveSuffix,boundary]
      rw [act]
      by_cases e : a=u
      · subst a; simp [eligible,triggerRead]
      · simp [eligible,triggerRead,e]
    | succ k => rw [lemma92StreamingTrigger_eligible_succ _ _ _ _ _ (by omega),lemma92StreamingTrigger_suffix_succ,ih k (by omega)]

theorem trigger_online (S : List Label) (A : List Bool) (u v a : Label) (c : ℕ) (first : Bool)
    (ann : ∀ j≤ S.length,A.getD j false=boundary first (S.take j)) :
    triggerHit u v c (S.foldl (triggerRead u c) (triggerStart c first)) a=true ↔
      ∃ x∈trigOcc (S++[a]) A u c v, x+c=S.length := by
  have hit (q : TriggerState c) : triggerHit u v c q a=true ↔ a=v ∧ eligible u q c := by
    simp [triggerHit,eligible,and_assoc]
  rw [hit,trigger_suffix _ _ _ _ _ le_rfl]
  constructor
  · rintro ⟨rfl,U,he,hb⟩
    have hx : U.length+c=S.length := by simp [he]
    refine ⟨U.length,List.mem_filter.mpr ⟨List.mem_range.mpr (by simp; omega),?_⟩,hx⟩
    apply decide_eq_true; constructor
    · simp [he,slice,List.append_assoc]; omega
    · rw [ann _ (by omega),he,List.take_left]; exact hb
  · rintro ⟨x,mem,fit⟩
    obtain ⟨eqn,on⟩:=of_decide_eq_true (List.mem_filter.mp mem).2
    have hle : x≤ S.length := by omega
    have hh : slice (S++[a]) x (x+c+1)=S.drop x++[a] := by
      unfold slice
      rw [List.drop_append_of_le_length hle,List.take_of_length_le (by simp; omega)]
    rw [hh] at eqn
    have ha : a=v := by simpa using congrArg List.getLast? eqn
    subst a
    refine ⟨rfl,S.take x,?_,?_⟩
    · rw [←List.append_cancel_right eqn,List.take_append_drop]
    · rw [←ann _ hle]; exact on

end ExactPatternStream.ImplementationProof
end

/- Stage.HashDimensions -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream

theorem hash_width (L b : ℕ) (s : HSeed L b) (x : List Bool) (hx : x.length=L) :
    (hashEval L b s x).length=b := by
  classical
  unfold hashEval
  split_ifs with hab small
  · simp [hx]; omega
  · simp
  · have hd:=at_least_three_blocks (Nat.lt_of_not_ge hab) (show 4≤ b by omega)
    have hw : (applyRounds (List.ofFn s) (hashPhi L b x)).length=2 := by
      rw [rounds_len,List.length_ofFn]
      simpa [hashRounds,hab,small,hashPhi] using rounds_reach (hashBlocks L b) (by omega)
    obtain ⟨a,c,he⟩:=List.length_eq_two.mp hw
    rw [he]; simp [hashPsi,natBits,hashQ]; omega

end ExactPatternStream.HashProof
end

/- Stage.PackedLayout -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem startBit_succ (width : ℕ → ℕ) (i : ℕ) :
    startBit width (i+1)=startBit width i+width i := Finset.sum_range_succ ..

theorem startBit_mono (width : ℕ → ℕ) : Monotone (startBit width) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [startBit_succ]; omega

end ExactPatternStream.PackedRAM
end

/- Stage.LabelCode -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream

theorem counter_fields {σ m : ℕ} {z : ℕ×ℕ} (h : IsCounter (kCnt σ m) z)
    (hv : val z≤2^bigL σ m) : z.1<2^(kCnt σ m+1) ∧ z.2<2^expBits σ m := by
  refine ⟨h.1,?_⟩
  have hb : bigL σ m+1≤2^expBits σ m := Nat.le_pow_clog (by decide) _
  by_cases hz : z.1=0
  · have he:=h.2 (by rw [hz]; positivity); omega
  · have le : 2^z.2≤ val z := by unfold val; exact Nat.le_mul_of_pos_left _ (by omega)
    have exp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (le.trans hv)
    omega

end ExactPatternStream.SoundProof
end

/- Stage.ExpansionAlign -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

theorem expand_eq {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (hm : StrictMono ρ)
    {j : ℕ} (hj : j< S.length) :
    (expand S ρ z).getD (ρ j) z=S.getD j z := by
  have he : (List.range S.length).find? (fun i => ρ i == ρ j)=some j := by
    cases h : (List.range S.length).find? (fun i => ρ i == ρ j) with
    | none =>
      have hbad := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
      simp at hbad
    | some k =>
      have htest := List.find?_some h
      change (ρ k == ρ j)=true at htest
      exact congrArg some (hm.injective (beq_iff_eq.mp htest))
  have hbound := hm hj
  simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hbound,he]

theorem expand_other {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (j : ℕ)
    (hn : ∀ i< S.length, ρ i≠j) : (expand S ρ z).getD j z=z := by
  have he : (List.range S.length).find? (fun i => ρ i == j)=none := by
    apply List.find?_eq_none.mpr
    intro k hk
    simp [hn k (List.mem_range.mp hk)]
  by_cases hj : j< ρ S.length <;>
    simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,he]

end ExactPatternStream.CompletenessProof
end

/- Stage.LeafPrefix -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

theorem position_split {α : Type*} (S : List α) (r : ℕ → ℕ) (h : StrictMono r)
    (pad : α) (q : ℕ) (hq : q< S.length) :
    let H:=expand S r pad
    slice H (r q) (r (q+1)) =
      S[q] :: List.replicate (r (q+1)-r q-1) pad := by
  let H := expand S r pad
  have hspan : r q< r (q+1) := h (Nat.lt_succ_self q)
  have hmax : r (q+1) ≤ H.length := by simpa [H,expand] using h.monotone hq
  have hlen : (slice H (r q) (r (q+1))).length = r (q+1)-r q := by simp [slice]; omega
  change slice H (r q) (r (q+1)) = _
  have hlenR : (slice H (r q) (r (q+1))).length=(S[q] :: List.replicate (r (q+1)-r q-1) pad).length := by
    rw [hlen]; simp only [List.length_cons,List.length_replicate]; omega
  apply List.ext_getElem hlenR
  intro i hi _
  rw [hlen] at hi
  have hxi : r q+i< H.length := by omega
  cases i with
  | zero =>
    have he := expand_eq S r pad h hq
    simpa [H,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show r q< H.length by omega),
      List.getElem?_eq_getElem hq] using he
  | succ i =>
    have he := expand_other S r pad (r q+(i+1)) (by
      intro k _ hk
      have hl : q< k := h.lt_iff_lt.mp (by omega)
      have hu : k< q+1 := h.lt_iff_lt.mp (by omega)
      omega)
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hxi,H] using he

theorem erase_pad_leaves (i w n : ℕ) :
    erase (leavesOf (List.replicate n (ParseTree.padding i w))) .hash=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [List.replicate_succ,leavesOf,ParseTree.leaves,erase,List.filter_append] using ih

theorem erased_prefix (S : List ParseTree) (r : ℕ→ℕ) (h : StrictMono r) (hz : r 0=0)
    (i w q : ℕ) (hq : q ≤ S.length) :
    erase (leavesOf ((expand S r (.padding i w)).take (r q))) .hash =
      erase (leavesOf (S.take q)) .hash := by
  induction q with
  | zero => simp [hz]
  | succ q ih =>
    specialize ih (by omega)
    let H := expand S r (.padding i w)
    have hs := position_split S r h (.padding i w) q hq
    rw [prefix_split H (r q) (r (q+1)) (h.monotone (by omega)),hs,
      List.take_succ_eq_append_getElem (by omega : q< S.length)]
    simp only [leaves_append,List.singleton_append]
    change erase (leavesOf (H.take (r q)) ++ (S[q].leaves ++
      leavesOf (List.replicate (r (q+1)-r q-1) (.padding i w)))) .hash = _
    simp only [erase,List.filter_append] at ih ⊢
    rw [ih]
    have hp := erase_pad_leaves i w (r (q+1)-r q-1)
    simp only [erase] at hp
    simp [hp,leavesOf,ParseTree.leaves]

end ExactPatternStream.CompletenessProof
end

/- Stage.EndpointTransport -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

theorem expanded_width (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (hw : ∀ t∈S, t.leaves.length=w) : ∀ t∈expand S r (.padding i w), t.leaves.length=w := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
  · simp [ParseTree.leaves]

end ExactPatternStream.CompletenessProof
end

/- Stage.ForestGroups -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem chunk_cover {A : Type*} (S : List A) (g : ℕ) :
    (chunks id S g).flatten ++ slice S ((S.length/g)*g) S.length = S := by
  have aux (q : ℕ) : ((List.range q).map (fun j => slice S (j*g) ((j+1)*g))).flatten=S.take (q*g) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact (prefix_split S _ _ (Nat.mul_le_mul_right _ (by omega))).symm
  change ((List.range _).map _).flatten ++ _=_
  simp only [id_eq]
  rw [aux]
  have tail : slice S ((S.length/g)*g) S.length=S.drop ((S.length/g)*g) := List.take_of_length_le (by simp)
  rw [tail,List.take_append_drop]

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

theorem covered_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (Z : List (Bool×ParseTree)) :
    let g:=c+2
    leavesOf (chunks (parentNode F i u v c) Z g) ++ leavesOf ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd) =
      leavesOf (Z.map Prod.snd) := by
  let g:=c+2
  let C:=chunks id Z g
  let R:=slice Z ((Z.length/g)*g) Z.length
  have cover : C.flatten++R=Z := chunk_cover Z g
  have he (cs : List (List (Bool×ParseTree))) :
      leavesOf (cs.map (parentNode F i u v c))=leavesOf (cs.flatten.map Prod.snd) := by
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      change (parentNode F i u v c x).leaves ++ leavesOf (xs.map (parentNode F i u v c))=_
      rw [parent_leaves,ih,List.flatten_cons,List.map_append,leaves_append]
  have hmap : chunks (parentNode F i u v c) Z g=C.map (parentNode F i u v c) := by simp [C,chunks,List.map_map]
  change leavesOf (chunks _ Z g) ++ leavesOf (R.map Prod.snd)=_
  rw [hmap,he,← leaves_append,← List.map_append,cover]

theorem grouped_width (F : GroupHash) (i : ℕ) (u v : Label) (c w : ℕ) (Z : List (Bool×ParseTree))
    (hw : ∀ z∈Z, z.2.leaves.length=w) :
    ∀ t∈chunks (parentNode F i u v c) Z (c+2), t.leaves.length=w*(c+2) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_range] at hj
  let g:=c+2
  have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  have hl : G.length=g := by
    simp only [G,slice,List.length_take,List.length_drop]
    rw [Nat.add_mul,one_mul] at *
    omega
  change (parentNode F i u v c G).leaves.length=_
  rw [parent_leaves,leavesOf,flat_length _ _ w]
  · rw [List.length_map,hl,Nat.mul_comm]
  · intro t hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact hw _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))

end ExactPatternStream.CompletenessProof
end

/- Stage.PadGeometry -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92PadGeometry_trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92PadGeometry_slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem lemma92PadGeometry_slices_join {α : Type*} (S : List α) {p a e : ℕ} (hp : p ≤ a) (he : a ≤ e) :
    slice S p a ++ slice S a e = slice S p e := by
  unfold slice
  conv_rhs => rw [show e-p = (a-p)+(e-a) by omega, List.take_add, List.drop_drop]
  rw [show p+(a-p) = a by omega]

private theorem lemma92PadGeometry_valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : lemma92PadGeometry_Valid S u v c p (a::xs)) : lemma92PadGeometry_Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem lemma92PadGeometry_valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : lemma92PadGeometry_Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => lemma92PadGeometry_trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private theorem lemma92PadGeometry_piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (lemma92PadGeometry_piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [lemma92PadGeometry_piece, lemma92PadGeometry_slice_len S ha]; omega

private theorem lemma92PadGeometry_marks_len {n : ℕ} (hn : 0 < n) : (lemma92PadGeometry_marks n).length = n := by simp [lemma92PadGeometry_marks]; omega

private theorem lemma92PadGeometry_loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,lemma92PadGeometry_slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (lemma92PadGeometry_valid_tail hv) he
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := lemma92PadGeometry_piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (lemma92PadGeometry_marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,lemma92PadGeometry_marks_len (show 0< Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := lemma92PadGeometry_loop_lengths S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem lemma92PadGeometry_shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

private theorem lemma92PadGeometry_split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : lemma92PadGeometry_Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ lemma92PadGeometry_Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := lemma92PadGeometry_piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := lemma92PadGeometry_piece_len S u v hash c p z (by omega)
    have hvalid := lemma92PadGeometry_valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := lemma92PadGeometry_shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, lemma92PadGeometry_marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change lemma92PadGeometry_marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, lemma92PadGeometry_marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega

private theorem lemma92PadGeometry_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem lemma92PadGeometry_trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : lemma92PadGeometry_Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := lemma92PadGeometry_valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,lemma92PadGeometry_shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert lemma92PadGeometry_piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (lemma92PadGeometry_piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := lemma92PadGeometry_valid_triggers S A u v c hne
  have hdiv := lemma92PadGeometry_trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := lemma92PadGeometry_split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]

private theorem lemma92PadGeometry_piece_original {α : Type*} (S : List α) (u v z : α) (c p a : ℕ)
    (hp : p≤ a) (hend : a+c+1≤ S.length) (word : slice S a (a+c+1)=List.replicate c u++[v]) :
    lemma92PadGeometry_piece S u v z c p a=slice S p (a+c+1)++List.replicate (padCount c (a-p)) z := by
  dsimp only [lemma92PadGeometry_piece]
  rw [lemma92PadGeometry_slice_len S (by omega : a≤ S.length),←lemma92PadGeometry_slices_join S hp (show a≤ a+c+1 by omega),word]
  simp [List.append_assoc]

private theorem lemma92PadGeometry_loop_copy {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (k : ℕ) (hp : p≤ k) (hk : k< S.length) :
    (padLoop S u c v z p xs).1.getD (k-p+padShift c k p xs) z = S.getD k z := by
  induction xs generalizing p with
  | nil =>
    have hidx : k-p<(slice S p S.length).length := by simp [slice]; omega
    simpa [padLoop,padShift,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
      show k-p< S.length-p by omega,show p+(k-p)=k by omega]
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    let e:=a+c+1
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:= (padLoop S u c v z e xs).1
    have hs : Y=slice S p e++List.replicate (padCount c (a-p)) z := lemma92PadGeometry_piece_original S u v z c p a hpa hen hw
    have hl : Y.length=e-p+padCount c (a-p) := by rw [hs,List.length_append,lemma92PadGeometry_slice_len S hen,List.length_replicate]
    change (Y++R).getD (k-p+padShift c k p (a::xs)) z=_
    by_cases hek : e≤ k
    · rw [padShift,if_pos hek]
      have hpos : k-p+(padCount c (a-p)+padShift c k e xs)=Y.length+(k-e+padShift c k e xs) := by
        dsimp [e] at *; omega
      rw [hpos]
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ih e (lemma92PadGeometry_valid_tail hv) hek
    · rw [padShift,if_neg hek,Nat.add_zero,hs,List.append_assoc]
      have hi : k-p<(slice S p e).length := by rw [lemma92PadGeometry_slice_len S hen]; dsimp [e] at *; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk]
      simp [slice,show p+(k-p)=k by omega]

private theorem lemma92PadGeometry_loop_erase {α : Type*} [DecidableEq α] (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) :
    erase (padLoop S u c v z p xs).1 z=erase (slice S p S.length) z := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    change erase (lemma92PadGeometry_piece S u v z c p a++_) z=_
    rw [lemma92PadGeometry_piece_original S u v z c p a hpa hen hw,←lemma92PadGeometry_slices_join S (show p≤ a+c+1 by omega) hen]
    have hh:=ih (a+c+1) (lemma92PadGeometry_valid_tail hv)
    simpa [erase,List.filter_append,List.filter_replicate] using congrArg (erase (slice S p (a+c+1)) z ++ ·) hh

theorem copied_symbol {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c k : ℕ) (hne : u≠v) (hk : k< S.length) :
    (pad S A u c v z).1.getD (padRho S A u c v k) z=S.getD k z := by
  simpa only [pad,padRho,Nat.sub_zero] using lemma92PadGeometry_loop_copy S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) k (Nat.zero_le _) hk

theorem unpad_symbols {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c : ℕ) (hne : u≠v) (hz : z∉S) : erase (pad S A u c v z).1 z=S := by
  have hs : erase S z=S := List.filter_eq_self.mpr (fun y hy => by simpa using (show y≠z by rintro rfl; contradiction))
  simpa [pad,slice,hs] using lemma92PadGeometry_loop_erase S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne)

end ExactPatternStream.CompletenessProof
end

/- Stage.LevelShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

theorem groups_shape (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (stack : List ParseTree) (hne : u≠v) (h : Shape w S A stack) :
    let G:=padGroup F i w u c v S A
    Shape (w*(c+2)) G.2.2.2.2.1 G.2.2.2.2.2.1 (G.2.2.2.2.2.2++stack) := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  let q:=Z.length/g
  let R:=tailNodes Z g
  let par:=parentNode F i u v c
  have hwH : ∀ t∈H, t.leaves.length=w := expanded_width S _ i w h.width
  obtain ⟨hC,hZ,_⟩ := payload_spec S A i w u c v hne
  change C.length=H.length+1 at hC
  change Z.length=H.length at hZ
  have hwZ : ∀ z∈Z, z.2.leaves.length=w := fun z hz => hwH _ (List.of_mem_zip hz).2
  change Shape (w*g) (chunks par Z g) (groupedBits C q g) (R++stack)
  constructor
  · simp [chunks,groupedBits,q]
  · intro j hj
    have hj' : j< q := by simpa [chunks,q] using hj
    have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self _ _)
    have hg : 0< g := by dsimp [g]; omega
    have hstart : j*g< Z.length := by rw [Nat.add_mul,one_mul] at he; omega
    have hs : (slice Z (j*g) ((j+1)*g)).head?=some Z[j*g] := by
      simp [slice,Nat.add_mul,List.head?_take,List.head?_drop,hg.ne',List.getElem?_eq_getElem hstart]
    have hget : (groupedBits C q g).getD j false=C.getD (j*g) false := by
      simp [groupedBits,List.getD_eq_getElem?_getD,show j< q+1 by omega]
    rw [hget]
    simp only [chunks,List.getElem_map,List.getElem_range,par,parentNode,nodeAnn,hs,Option.map_some,Option.getD_some]
    have hpos : j*g< C.length := by omega
    simp [Z,payload,C,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpos]
  · intro j hj
    obtain ⟨t,hh,he⟩ := List.mem_map.mp hj
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    simp [par,parentNode,ParseTree.label] at he
  · exact grouped_width F i u v c w Z hwZ
  · have hlen : R.length=Z.length%g := by
      simp [R,tailNodes,slice,Nat.mod_eq_sub_div_mul]
    have hwr : (leavesOf R).length=R.length*w := flat_length _ _ _ (by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact hwZ _ (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
    rw [leaves_append,List.length_append,hwr,hlen,Nat.mul_comm w g]
    have hmod := Nat.mod_lt Z.length (show 0< g by dsimp [g]; omega)
    have lim := Nat.mul_le_mul_right w hmod
    rw [Nat.succ_mul] at lim
    have ht := h.remainder
    omega

end ExactPatternStream.CompletenessProof
end

/- Stage.RootShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem root_shapes (P T : List ℕ) :
    Shape 1 (.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true))
      (false::List.replicate (P.length+1) true) [] ∧
    Shape 1 (T.map (fun a => ParseTree.base (.sym a) true)) (List.replicate (T.length+1) true) [] := by
  constructor
  · constructor
    · simp
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons,List.length_map,Nat.add_lt_add_iff_right] at hj
        simp [nodeAnn,List.getD,List.getElem?_eq_getElem,show j< P.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hm
      · rfl
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm; rfl
    · decide
  · constructor
    · simp
    · intro j hj
      simp only [List.length_map] at hj
      simp [nodeAnn,List.getD,show j< T.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl
    · decide

end ExactPatternStream.CompletenessProof
end

/- Stage.ReachableShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream ResidualProof

private theorem lemma92ReachableShape_all_shapes (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hp : Shape w P A sP) (ht : Shape w T C sT) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, BothShapes L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L hL; simp only [buildFrom,List.mem_singleton] at hL; subst L; exact ⟨hp,ht⟩
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with hl hs
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hm
      · exact ⟨hp,ht⟩
      · have huv := (trigger_parameters (labels P) hl hs).2.2
        exact ih _ _ _ _ _ _ _ _ _ _ (groups_shape F i w _ _ _ P A sP huv hp)
          (groups_shape F i w _ _ _ T C sT huv ht) L hm

theorem reachable_shape (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    BothShapes (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j ∈ B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  obtain ⟨hp,ht⟩ := root_shapes P T
  exact lemma92ReachableShape_all_shapes F _ _ _ _ _ _ _ _ _ _ _ hp ht _ hmem

end ExactPatternStream.CompletenessProof
end

/- Stage.AnnotationPad -/
section
namespace ExactPatternStream.AnnotationProof

private theorem lemma92AnnotationPad_raw_block (S : List Label) (A : List Bool) (i c a : ℕ) (u v : Label)
    (h : Follows S A) (fresh : Label.marker i ∉ S) (fit : a+(c+2) ≤ S.length) :
    alphaGroup i u v c (slice S a (a+(c+2))) = decide (a+1 ∈ trigOcc S A u c v) := by
  let G := slice S a (a+(c+2))
  have len : G.length=c+2 := by simp [G,slice]; omega
  have last_ne : G.getD (c+1) default ≠ Label.marker i := by
    have hk : c+1< G.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
    intro eqn
    exact fresh (eqn ▸ List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hk)))
  have first : G.getD 0 default = S.getD a default := by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show a< S.length by omega),G,slice]
  have tail : G.drop 1 = slice S (a+1) (a+1+c+1) := by
    simp [G,slice,List.drop_take,List.drop_drop,Nat.add_assoc]; omega
  have prior := h (a+1) (by omega) (by omega)
  change alphaGroup i u v c G=_
  rw [alphaGroup, first, tail, ←show A.getD (a+1) false=alphaOf (S.getD a default) by simpa using prior]
  rw [decide_eq_false last_ne]
  simp [trigOcc,show a+1< S.length-c by omega]

private theorem lemma92AnnotationPad_raw_slice (S : List Label) (p e a b : ℕ) (hle : a+b ≤ e-p) :
    slice (slice S p e) a (a+b) = slice S (p+a) (p+a+b) := by
  simp only [slice,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

private theorem lemma92AnnotationPad_slice_left {α : Type*} (X Y : List α) (a b : ℕ) (h : a+b ≤ X.length) :
    slice (X++Y) a (a+b) = slice X a (a+b) := by
  simp only [slice,List.drop_append_of_le_length (show a≤ X.length by omega),Nat.add_sub_cancel_left,
    List.take_append_of_le_length (show b≤(X.drop a).length by simp; omega)]

private theorem lemma92AnnotationPad_slice_right {α : Type*} (X Y : List α) (a b : ℕ) (h : X.length≤ a) :
    slice (X++Y) a (a+b)=slice Y (a-X.length) (a-X.length+b) := by
  simp [slice,List.drop_append,List.drop_eq_nil_of_le h]

private theorem lemma92AnnotationPad_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hm := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hm
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ) := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact dvd_add (dvd_refl _) h
  exact_mod_cast hh

private theorem lemma92AnnotationPad_whole_gap {g a b : ℕ} (ha : g∣a) (hb : g∣b) (hlt : a< b) : a+g≤ b := by
  have := Nat.le_of_dvd (show 0< b-a by omega) (Nat.dvd_sub hb ha)
  omega

private theorem lemma92AnnotationPad_marks_len (n : ℕ) (hp : 0< n) : (lemma92AnnotationPad_marks n).length=n := by simp [lemma92AnnotationPad_marks]; omega

private theorem lemma92AnnotationPad_marks_at (n k : ℕ) (hk : k< n) : (lemma92AnnotationPad_marks n).getD k false=decide (k+1=n) := by
  by_cases h : k+1=n
  · subst n; simp [lemma92AnnotationPad_marks,List.getD]
  · have hl : k<(List.replicate (n-1) false).length := by simp; omega
    simp [lemma92AnnotationPad_marks,List.getD_eq_getElem?_getD,List.getElem?_append_left hl,h]

private theorem lemma92AnnotationPad_block_ending_marker (X : List Label) (i n b c : ℕ) (u v : Label)
    (h : b+(c+2)=X.length+n) (hn : 0< n) :
    alphaGroup i u v c (slice (X++List.replicate n (.marker i)) b (b+(c+2)))=true := by
  let W:=X++List.replicate n (Label.marker i)
  let G:=slice W b (b+(c+2))
  have hg : c+1< G.length := by simp [G,W,slice]; omega
  have hl : X.length≤ b+(c+1) := by omega
  have hx : G.getD (c+1) default=Label.marker i := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hg,Option.getD_some]
    simp only [G,W,slice,List.getElem_take,List.getElem_drop,List.getElem_append_right hl,List.getElem_replicate]
  change alphaGroup i u v c G=true
  rw [alphaGroup,hx]; simp

private theorem lemma92AnnotationPad_loop_blocks (S : List Label) (A : List Bool) (u v : Label) (i c : ℕ)
    (ann : Follows S A) (fresh : Label.marker i ∉ S)
    (xs : List ℕ) (p : ℕ)
    (sep : xs.Pairwise (fun a b => a+c+1≤ b))
    (rem : ∀ k, k∈xs ↔ p≤ k ∧ k∈trigOcc S A u c v) :
    let R:=padLoop S u c v (.marker i) p xs
    ∀ b, c+2∣b → b+(c+2)≤ R.1.length →
      R.2.getD (b+(c+1)) false = alphaGroup i u v c (slice R.1 b (b+(c+2))) := by
  induction xs generalizing p with
  | nil =>
    dsimp only
    intro b hb fit
    change b+(c+2) ≤ (slice S p S.length).length at fit
    have fit' : b+(c+2)≤ S.length-p := by simpa [slice] using fit
    have hraw:=lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by omega)
    have hno : p+b+1 ∉ trigOcc S A u c v := fun h =>
      List.not_mem_nil ((rem _).2 ⟨by omega,h⟩)
    change (List.replicate (slice S p S.length).length false).getD (b+(c+1)) false =
      alphaGroup i u v c (slice (slice S p S.length) b (b+(c+2)))
    rw [List.getD_replicate (h:=show b+(c+1)<(slice S p S.length).length by omega),
      lemma92AnnotationPad_raw_slice S p S.length b (c+2) fit',hraw,decide_eq_false hno]
  | cons x xs ih =>
    obtain ⟨px,xmem⟩:=(rem x).1 (.head _)
    obtain ⟨xb,xword,xact⟩ : x< S.length-c ∧ slice S x (x+c+1)=List.replicate c u++[v] ∧ A.getD x false=true := by
      simpa [trigOcc] using xmem
    let e:=x+c+1
    let g:=c+2
    let D:=slice S p e
    let n:=padCount c (x-p)
    let Y:=D++List.replicate n (.marker i)
    let R:=padLoop S u c v (.marker i) e xs
    have xl : (slice S p x).length=x-p := by simp [slice]; omega
    have dl : D.length=x-p+c+1 := by simp [D,e,slice]; omega
    have yl : Y.length=x-p+c+1+n := by simp [Y,dl]
    have yd : g∣Y.length := by rw [yl]; exact lemma92AnnotationPad_piece_dvd c (x-p)
    have yp : 0< Y.length := by omega
    have ng : n< g := by
      have hh:=Int.emod_lt_of_pos (1-((x-p:ℕ):ℤ)) (show (0:ℤ)< c+2 by omega)
      dsimp [n,g,padCount]; omega
    have xy : slice S p x ++ List.replicate c u ++ [v]=D := by
      rw [List.append_assoc,←xword]
      unfold D slice
      conv_rhs => rw [show e-p=(x-p)+(e-x) by dsimp [e]; omega,List.take_add,List.drop_drop]
      rw [show p+(x-p)=x by omega]
    have factor : padLoop S u c v (.marker i) p (x::xs) = (Y++R.1, lemma92AnnotationPad_marks Y.length++R.2) := by
      simp only [padLoop,xl,xy]
      rfl
    have sep' := List.pairwise_cons.mp sep
    have rem' : ∀ k, k∈xs ↔ e≤ k ∧ k∈trigOcc S A u c v := by
      intro k
      constructor
      · intro hk; exact ⟨sep'.1 _ hk,((rem _).1 (.tail _ hk)).2⟩
      · rintro ⟨h,hm⟩
        have hk := (rem k).2 ⟨by dsimp [e] at h; omega,hm⟩
        exact List.mem_cons.mp hk |>.resolve_left (by dsimp [e] at h; omega)
    dsimp only
    rw [factor]
    intro b hb fit
    change g∣b at hb
    change b+g≤(Y++R.1).length at fit
    change (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=alphaGroup i u v c (slice (Y++R.1) b (b+g))
    by_cases inPiece : b+g ≤ Y.length
    · rw [lemma92AnnotationPad_slice_left _ _ _ _ inPiece]
      have bitRange : b+(c+1)<(lemma92AnnotationPad_marks Y.length).length := by rw [lemma92AnnotationPad_marks_len _ yp]; dsimp [g] at inPiece; omega
      rw [show (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=(lemma92AnnotationPad_marks Y.length).getD (b+(c+1)) false by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left bitRange], lemma92AnnotationPad_marks_at _ _ (by simpa [lemma92AnnotationPad_marks_len _ yp] using bitRange)]
      by_cases last : b+g=Y.length
      · have be : b+(c+1)+1=Y.length := by dsimp [g] at last; omega
        rw [decide_eq_true be]
        by_cases hz : n=0
        · have eqY : Y=D := by simp [Y,hz]
          have rawFit : b+g≤ e-p := by dsimp [e]; omega
          rw [eqY,lemma92AnnotationPad_raw_slice S p e b g rawFit,lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by dsimp [g,e] at rawFit; omega)]
          have eqx : p+b+1=x := by dsimp [g] at last; omega
          simp [eqx,xmem]
        · exact (lemma92AnnotationPad_block_ending_marker D i n b c u v (by simpa [Y] using last) (by omega)).symm
      · have less : b+g< Y.length := by omega
        have gap:=lemma92AnnotationPad_whole_gap (dvd_add hb (dvd_refl g)) yd less
        have rawFit : b+g≤ D.length := by omega
        have fit' : b+g≤ e-p := by dsimp [e]; omega
        rw [show slice Y b (b+g)=slice D b (b+g) from lemma92AnnotationPad_slice_left D _ b g rawFit,
          lemma92AnnotationPad_raw_slice S p e b g fit', lemma92AnnotationPad_raw_block S A i c (p+b) u v ann fresh (by dsimp [g,e] at fit'; omega)]
        have kx : p+b+1< x := by dsimp [g] at gap ng; omega
        have miss : p+b+1 ∉ trigOcc S A u c v := by
          intro hk
          rcases List.mem_cons.mp ((rem _).2 ⟨by omega,hk⟩) with he | ht
          · omega
          · have := sep'.1 _ ht; omega
        simp [miss,show b+(c+1)+1≠Y.length by dsimp [g] at less; omega]
    · have yb : Y.length≤ b := by
        have gap:=lemma92AnnotationPad_whole_gap yd (dvd_add hb (dvd_refl g)) (by omega)
        omega
      rw [lemma92AnnotationPad_slice_right Y R.1 b g yb]
      have bitAfter : (lemma92AnnotationPad_marks Y.length).length≤ b+(c+1) := by rw [lemma92AnnotationPad_marks_len _ yp]; omega
      have off : b+(c+1)-(lemma92AnnotationPad_marks Y.length).length=(b-Y.length)+(c+1) := by rw [lemma92AnnotationPad_marks_len _ yp]; omega
      rw [show (lemma92AnnotationPad_marks Y.length++R.2).getD (b+(c+1)) false=R.2.getD ((b-Y.length)+(c+1)) false by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right bitAfter,off]]
      have tailFit : (b-Y.length)+g≤ R.1.length := by
        simp only [List.length_append] at fit
        omega
      exact ih e sep'.2 rem' (b-Y.length) (Nat.dvd_sub hb yd) tailFit

theorem pad_block (S : List Label) (A : List Bool) (u v : Label) (i c b : ℕ)
    (distinct : u≠v) (ann : Follows S A) (fresh : Label.marker i ∉ S)
    (aligned : c+2∣b) (fit : b+(c+2)≤(pad S A u c v (.marker i)).1.length) :
    (pad S A u c v (.marker i)).2.getD (b+(c+2)) false =
      alphaGroup i u v c (slice (pad S A u c v (.marker i)).1 b (b+(c+2))) := by
  have sorted : (trigOcc S A u c v).Pairwise (·<·) := List.pairwise_lt_range.filter _
  have sep := sorted.imp_of_mem (fun hx hy hxy => ResidualProof.trigger_separation distinct hx hy hxy)
  exact lemma92AnnotationPad_loop_blocks S A u v i c ann fresh _ 0 sep (by simp) b aligned fit

end ExactPatternStream.AnnotationProof
end

/- Stage.PadCompare -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92PadCompare_card_other {A : Type*} [DecidableEq A] (W : List A) (z : A) :
    ((Finset.range W.length).filter (fun j => W.getD j z≠z)).card=(erase W z).length := by
  induction W with
  | nil => simp [erase]
  | cons a xs ih =>
    simp only [Finset.card_filter,List.length_cons,Finset.sum_range_succ'] at *
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih]
    by_cases ha : a=z <;> simp [erase,List.filter_cons,ha,Nat.add_comm]

theorem pad_support {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) (j : ℕ)
    (hval : (pad S C u c v z).1.getD j z≠z) :
    ∃ k< S.length, padRho S C u c v k=j := by
  classical
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let M:=(Finset.range W.length).filter (fun i => W.getD i z≠z)
  have hr : StrictMono r := rho_strict ..
  have len : W.length=r S.length := (pad_sizes S C u v z c hne).1
  have hsub : (Finset.range S.length).image r⊆M := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    have he:=Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hr he).trans_eq len.symm),?_⟩
    have e:=copied_symbol S C u v z c k hne he
    change W.getD (r k) z=S.getD k z at e
    rw [e]; simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he] using
      (show S[k]≠z by rintro eqn; exact hz (eqn ▸ List.getElem_mem he))
  have hcard : M.card=S.length := (lemma92PadCompare_card_other W z).trans (congrArg List.length (unpad_symbols S C u v z c hne hz))
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [hcard,Finset.card_image_of_injective _ hr.injective,Finset.card_range])
  have hj : j< W.length := by
    by_contra! h
    change W.getD j z≠z at hval
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h] at hval
  have hm : j∈M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hval⟩
  rw [←he] at hm
  obtain ⟨k,hk,eqn⟩:=Finset.mem_image.mp hm
  exact ⟨k,Finset.mem_range.mp hk,eqn⟩

theorem padded_labels (S : List ParseTree) (C : List Bool) (u v : Label) (c i w : ℕ)
    (hne : u≠v) (hz : Label.marker i∉labels S) :
    labels (paddedNodes S C i w u c v)=(pad (labels S) C u c v (.marker i)).1 := by
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  let W:=(pad (labels S) C u c v (.marker i)).1
  have hr : StrictMono r := rho_strict ..
  have lh : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have lw : W.length=r S.length := by simpa [labels,r,W] using (pad_sizes (labels S) C u v (.marker i) c hne).1
  change labels H=W
  apply List.ext_getElem (by simp [labels,lh,lw])
  intro j hj hy
  have hj' : j< H.length := by simpa [labels] using hj
  by_cases hit : ∃ k< S.length, r k=j
  · obtain ⟨k,hk,rfl⟩:=hit
    have hsym:=copied_symbol (labels S) C u v (.marker i) c k hne (by simpa [labels] using hk)
    have htree:=expand_eq S r (.padding i w) hr hk
    change H.getD (r k) (.padding i w)=S.getD k (.padding i w) at htree
    change W.getD (r k) (.marker i)=(labels S).getD k (.marker i) at hsym
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hk,
      Option.getD_some] at htree
    simpa [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy,
      List.getElem?_eq_getElem hk,htree] using hsym.symm
  · have other:=expand_other S r (.padding i w) j (fun k hk eqn => hit ⟨k,hk,eqn⟩)
    change H.getD j (.padding i w)=.padding i w at other
    have hsym : W.getD j (.marker i)=.marker i := by
      by_contra hn
      obtain ⟨k,hk,he⟩:=pad_support (labels S) C u v (.marker i) c hne hz j hn
      exact hit ⟨k,by simpa [labels] using hk,he⟩
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some] at other
    simpa [labels,other,ParseTree.label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hy] using hsym.symm

end ExactPatternStream.SoundProof
end

/- Stage.GridOrigin -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92GridOrigin_count_lt (c d : ℕ) : padCount c d < c+2 := by
  have h:=Int.emod_lt_of_pos (1-(d:ℤ)) (show (0:ℤ)< c+2 by omega)
  unfold padCount; omega

private theorem lemma92GridOrigin_increment (c j p : ℕ) (xs : List ℕ) (hs : xs.Pairwise (·<·)) :
    let s:=padShift c j p xs
    let t:=padShift c (j+1) p xs
    t ≤ s+(c+1) ∧ (s< t → ∃ a∈xs, a+c+1=j+1) := by
  dsimp only
  induction xs generalizing p with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hf,ho⟩:=List.pairwise_cons.mp hs
    by_cases h : x+c+1≤ j
    · simp only [padShift,if_pos h,if_pos (show x+c+1≤ j+1 by omega)]
      obtain ⟨hb,he⟩:=ih (x+c+1) ho
      constructor
      · omega
      · intro ht
        obtain ⟨a,ha,hj⟩:=he (by omega)
        exact ⟨a,List.mem_cons_of_mem x ha,hj⟩
    · by_cases e : x+c+1=j+1
      · have hz : padShift c (j+1) (x+c+1) xs=0 := by
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hxy := hf y (by simp)
            rw [padShift,if_neg (by omega)]
        simp only [padShift,if_neg h,if_pos e.le,hz,Nat.add_zero,Nat.zero_add]
        exact ⟨by have := lemma92GridOrigin_count_lt c (x-p); omega, fun _ => ⟨x,by simp,e⟩⟩
      · simp only [padShift,if_neg h,if_neg (show ¬x+c+1≤ j+1 by omega)]; simp

theorem rho_gap {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c k : ℕ) (hne : u≠v) :
    let r:=padRho S C u c v
    r (k+1)≤ r k+(c+2) ∧ (r k+1< r (k+1) → c+2∣r (k+1)) := by
  let U:=trigOcc S C u c v
  have hs : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  obtain ⟨hb,he⟩:=lemma92GridOrigin_increment c k 0 U hs
  constructor
  · change k+1+padShift c (k+1) 0 U≤(k+padShift c k 0 U)+(c+2)
    omega
  · intro hg
    change k+padShift c k 0 U+1< k+1+padShift c (k+1) 0 U at hg
    obtain ⟨a,ha,he'⟩:=he (by omega)
    have hdiv := (trigger_boundary S C u v z c a hne ha).1
    rwa [he'] at hdiv

theorem grid_origin (r : ℕ→ℕ) (g n b : ℕ) (hr : StrictMono r) (hz : r 0=0) (hg : 0< g)
    (hgap : ∀ k, r (k+1)≤ r k+g ∧ (r k+1< r (k+1) → g∣r (k+1)))
    (hd : g∣b) (hb : b< r n) : ∃ k< n, r k=b := by
  have hex : ∃ j, b< r j := ⟨n,hb⟩
  let j:=Nat.find hex
  have hj : b< r j := Nat.find_spec hex
  have hjn : j≤ n := Nat.find_min' hex hb
  have hjp : j≠0 := by rintro he; rw [he,hz] at hj; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hjp
  have hlo : r k≤ b := le_of_not_gt (Nat.find_min hex (show k< j by omega))
  refine ⟨k,by omega,?_⟩
  by_contra! hne
  have hlt : r k< b := by omega
  rw [hk] at hj
  change b< r (k+1) at hj
  obtain ⟨hwidth,hdiv⟩:=hgap k
  obtain ⟨v,hv⟩:=hdiv (by omega)
  obtain ⟨q,hq⟩:=hd
  have hprod : g*q< g*v := by omega
  have hqv : q< v := Nat.lt_of_mul_lt_mul_left hprod
  have hh:=Nat.mul_le_mul_left g (show q+1≤ v by omega)
  rw [Nat.mul_succ] at hh
  omega

theorem tree_at_boundary (S : List ParseTree) (C : List Bool) (u v : Label) (c i w b : ℕ)
    (hne : u≠v) (hd : c+2∣b) (hb : b<(paddedNodes S C i w u c v).length) :
    ∃ k< S.length, padRho (labels S) C u c v k=b ∧
      (paddedNodes S C i w u c v).getD b default=S.getD k default := by
  let r:=padRho (labels S) C u c v
  have hz : r 0=0 := by unfold r padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  obtain ⟨k,hk,he⟩:=grid_origin r (c+2) S.length b (rho_strict ..) hz (by omega)
    (fun k => rho_gap (labels S) C u v (.marker i) c k hne) hd (by simpa [paddedNodes,expand,r] using hb)
  refine ⟨k,hk,he,?_⟩
  have ex:=expand_eq S r (.padding i w) (rho_strict ..) hk
  rw [he] at ex
  simpa [paddedNodes,r,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (show b<(expand S r (.padding i w)).length from hb)] using ex

end ExactPatternStream.SoundProof
end

/- Stage.ActiveTrigger -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92ActiveTrigger_run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := lemma92ActiveTrigger_run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c< X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1< s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1< z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

end ExactPatternStream.CompletenessProof
end

/- Stage.PatternBoundary -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤ P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1< Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.SoundProof
end

/- Stage.RawHeads -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

private theorem lemma92RawHeads_head_forest {S : List ParseTree} {h : 0< S.length} (hh : RawHead S[0].leaves) :
    RawHead (leavesOf S) := by
  cases S with
  | nil => simp at h
  | cons t ts =>
    obtain ⟨a,ha⟩:=hh
    refine ⟨a,?_⟩
    change (t.leaves++leavesOf ts).head?=_
    simp [List.head?_append,show t.leaves.head?=some (.sym a) from ha]

private theorem lemma92RawHeads_head_slice (S : List ParseTree) {b e : ℕ} (hb : b< S.length) (he : b< e)
    (h : RawHead S[b].leaves) : RawHead (leavesOf (slice S b e)) := by
  have hpos : 0<(slice S b e).length := by simp [slice]; omega
  apply lemma92RawHeads_head_forest (h:=hpos)
  simpa only [slice,List.getElem_take,List.getElem_drop,Nat.add_zero] using h

private theorem lemma92RawHeads_good_grid (S : List ParseTree) (C : List Bool) (u v : Label) (c i w skip j : ℕ)
    (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) (hb : skip≤ j)
    (hj : j*(c+2)<(paddedNodes S C i w u c v).length) :
    RawHead ((paddedNodes S C i w u c v)[j*(c+2)]).leaves := by
  obtain ⟨k,hk,he,ht⟩:=tree_at_boundary S C u v c i w (j*(c+2)) hne (dvd_mul_left ..) hj
  have hsame : (paddedNodes S C i w u c v)[j*(c+2)]=S[k] := by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using ht
  rw [hsame]
  apply hs k hk
  by_contra! hlt
  have hzero : k=0 := by omega
  subst k
  have h0 : padRho (labels S) C u c v 0=0 := by
    unfold padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  rw [h0] at he
  have hjp : 0< j := by omega
  have hz:=Nat.mul_pos hjp (show 0< c+2 by omega)
  omega

theorem raw_group (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w skip : ℕ) (hne : u≠v) (hs : RawNodes skip S) (hskip : skip≤1) :
    let G:=padGroup F i w u c v S C
    RawNodes skip G.2.2.2.2.1 ∧
      (skip≤ G.2.2.2.2.1.length → G.2.2.2.2.2.2≠[] → RawHead (leavesOf G.2.2.2.2.2.2)) := by
  let g:=c+2
  let H:=paddedNodes S C i w u c v
  let Z:=payload S C i w u c v
  let f:=parentNode F i u v c
  let q:=Z.length/g
  have hg : 0< g := by dsimp [g]; omega
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  have hlen : Z.length=H.length := (payload_spec S C i w u c v hne).2.1
  have maps (a b : ℕ) : (slice Z a b).map Prod.snd=slice H a b := by simp [←hz,slice]
  constructor
  · intro j hj hsj
    change j<(chunks f Z g).length at hj
    have hjq : j< q := by simpa [chunks,q] using hj
    have hbound := (Nat.mul_le_mul_right g (show j+1≤ q by omega)).trans (Nat.div_mul_le_self Z.length g)
    have hjh : j*g< H.length := by rw [Nat.add_mul,one_mul] at hbound; omega
    have hhead:=lemma92RawHeads_good_grid S C u v c i w skip j hne hs hskip hsj hjh
    have hcur:=lemma92RawHeads_head_slice H hjh (show j*g<(j+1)*g by rw [Nat.add_mul,one_mul]; omega) hhead
    change RawHead ((chunks f Z g)[j]).leaves
    simpa [chunks,f,parent_leaves,maps] using hcur
  · intro hsq hR
    change skip≤(chunks f Z g).length at hsq
    have hskipq : skip≤ q := by simpa [chunks,q] using hsq
    change (slice Z (q*g) Z.length).map Prod.snd≠[] at hR
    have hbound : q*g< Z.length := by
      by_contra! bad
      simp [slice,List.drop_eq_nil_of_le bad] at hR
    have hjh : q*g< H.length := hbound.trans_eq hlen
    have hhead := lemma92RawHeads_good_grid S C u v c i w skip q hne hs hskip hskipq hjh
    change RawHead (leavesOf ((slice Z (q*g) Z.length).map Prod.snd))
    rw [maps]
    exact lemma92RawHeads_head_slice H hjh hbound hhead

end ExactPatternStream.SoundProof
end

/- Stage.ReachableHeads -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92ReachableHeads_all_heads (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hp : RawNodes 1 P) (ht : RawNodes 0 T) (hs : leavesOf sP≠[] → RawHead (leavesOf sP)) :
    ∀ L∈buildFrom F fuel i w P A T C RP RT sP sT, HeadInvariant L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hstop
    · intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
    · intro L h; rcases List.mem_singleton.mp h with rfl; exact ⟨hp,ht,hs⟩
    · intro L h
      rcases List.mem_cons.mp h with rfl|hnext
      · exact ⟨hp,ht,hs⟩
      · let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        let G:=padGroup F i w u c v P A
        let R:=G.2.2.2.2.2.2
        obtain ⟨hne,hg,hstart,hzero,hone⟩:=pattern_boundary F i w P A h0 h1 hl hstop
        obtain ⟨hpa,hra⟩:=raw_group F P A u v c i w 1 hne hp le_rfl
        have hta := (raw_group F T C u v c i w 0 hne ht (by decide)).1
        have hq : 1≤ G.2.2.2.2.1.length := by
          let Z:=payload P A i w u c v
          change 1≤(chunks (parentNode F i u v c) Z (c+2)).length
          simp only [chunks,List.length_map,List.length_range]
          have hlen : Z.length=padRho (labels P) A u c v P.length := by
            simpa [Z,paddedNodes,expand] using (payload_spec P A i w u c v hne).2.1
          have hval := (rho_strict (labels P) A u c v).monotone hg
          change padRho (labels P) A u c v (c+2)=c+2 at hstart
          rw [hstart,←hlen] at hval
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hval)
        have htail : leavesOf (R++sP)≠[] → RawHead (leavesOf (R++sP)) := by
          rw [leaves_append]
          by_cases hnil : R=[]
          · simpa [hnil,leavesOf] using hs
          · obtain ⟨a,ha⟩:=hra hq hnil
            exact fun _ => ⟨a,by simp only [List.head?_append]; change ((leavesOf R).head?.or _)=_; rw [ha]; rfl⟩
        exact ih _ _ _ _ _ _ _ _ _ _ hzero hone hpa hta htail L hnext

theorem reachable_heads (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    HeadInvariant (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j∈B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  apply lemma92ReachableHeads_all_heads F _ _ _ _ _ _ _ _ _ _ _ rfl (by simp [List.getD]) _ _ _ _ hmem
  · intro z hz hpos
    cases z with
    | zero => omega
    | succ z => exact ⟨P[z]'(by simpa using hz), by simp [ParseTree.leaves]⟩
  · intro z hz _; exact ⟨T[z]'(by simpa using hz),by simp [ParseTree.leaves]⟩
  · simp [leavesOf]

end ExactPatternStream.SoundProof
end

/- Stage.LeafDeterminesLabel -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem parent_at (F : GroupHash) (S : List ParseTree) (C : List Bool) (u v : Label)
    (c i w j : ℕ) (hne : u≠v)
    (hj : j<(padGroup F i w u c v S C).2.2.2.2.1.length) :
    let G:=padGroup F i w u c v S C
    let g:=c+2
    let H:=paddedNodes S C i w u c v
    let groupNodes:=slice H (j*g) ((j+1)*g)
    G.2.2.2.2.1[j].leaves=leavesOf groupNodes ∧
      G.2.2.2.2.1[j].label=
        (let r:=F i u v c (labels groupNodes); Label.node r.1 r.2.1 r.2.2) := by
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let g:=c+2
  let f:=parentNode F i u v c
  have hz : Z.map Prod.snd=H := (payload_spec S C i w u c v hne).2.2
  let zs:=slice Z (j*g) ((j+1)*g)
  have hm : zs.map Prod.snd=slice H (j*g) ((j+1)*g) := by simp [zs,slice,←hz]
  have hb : (chunks f Z g)[j]=f zs := by simp [chunks,zs]
  dsimp only
  change (chunks f Z g)[j].leaves=_ ∧ (chunks f Z g)[j].label=_
  rw [hb]
  constructor
  · exact (parent_leaves F i u v c zs).trans (congrArg leavesOf hm)
  · have hl : zs.map (fun x => x.2.label)=labels (slice H (j*g) ((j+1)*g)) := by
      rw [←hm]; simp [labels,List.map_map,Function.comp_def]
    exact congrArg (fun xs => let out:=F i u v c xs; Label.node out.1 out.2.1 out.2.2) hl

end ExactPatternStream.SoundProof
end

/- Stage.Adjacent -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92Adjacent_core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

private theorem lemma92Adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1< topIndex (L::B)) : j< topIndex B := by
  simp [topIndex] at *; omega

private theorem lemma92Adjacent_all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨hne,hg,hr,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero =>
        refine ⟨hne,hg,?_,hr,rfl,rfl,rfl,rfl,rfl,?_⟩
        · let u:=(labels P).getD 1 default
          let c:=runLength (labels P) u
          exact run_word (labels P) u c rfl (show c+2≤(labels P).length by rw [show (labels P).length=P.length by simp [labels]]; exact hg)
        · apply lemma92Adjacent_core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (lemma92Adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  lemma92Adjacent_all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.SoundProof
end

/- Stage.AnnotationLevels -/
section
namespace ExactPatternStream.AnnotationProof
open SoundProof CompletenessProof

theorem group_follows {σ m : ℕ} (ω : Seeds σ m) (S : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (distinct : u≠v)
    (fresh : Label.marker i ∉ labels S) (ann : Follows (labels S) A) :
    let G:=padGroup (seededF ω) i w u c v S A
    Follows (labels G.2.2.2.2.1) G.2.2.2.2.2.1 := by
  let F:=seededF ω
  let G:=padGroup F i w u c v S A
  let Z:=payload S A i w u c v
  let g:=c+2
  let H:=paddedNodes S A i w u c v
  let D:=pad (labels S) A u c v (.marker i)
  have ph : labels H=D.1 := padded_labels S A u v c i w distinct fresh
  change Follows (labels G.2.2.2.2.1) G.2.2.2.2.2.1
  intro x hx fit
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show x≠0 by omega)
  have jq : j< G.2.2.2.2.1.length := by simpa [labels] using fit
  have q : j< Z.length/g := by
    change j<(chunks _ Z g).length at jq
    simpa only [chunks,List.length_map,List.length_range] using jq
  have size : Z.length=D.1.length := by
    rw [←ph,show (labels H).length=H.length by simp [labels]]
    exact (payload_spec S A i w u c v distinct).2.1
  have full : j*g+g≤ D.1.length := by
    rw [←size,←Nat.succ_mul]
    exact (Nat.mul_le_mul_right g q).trans (Nat.div_mul_le_self Z.length g)
  have pos := (parent_at F S A u v c i w j distinct jq).2
  let N:=slice H (j*g) ((j+1)*g)
  have lab : labels N=slice D.1 (j*g) (j*g+g) := by
    simp [N,slice,←ph,labels,Nat.succ_mul]
  change (groupedBits D.2 (Z.length/g) g).getD (j+1) false =
    alphaOf ((labels G.2.2.2.2.1).getD (j+1-1) default)
  have getb : (groupedBits D.2 (Z.length/g) g).getD (j+1) false = D.2.getD ((j+1)*g) false := by
    simp [groupedBits,List.getD_eq_getElem?_getD,show j+1< Z.length/g+1 by omega]
  have getl : (labels G.2.2.2.2.1).getD (j+1-1) default=G.2.2.2.2.1[j].label := by
    simp [labels,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem jq]
  rw [getb,getl,pos]
  change D.2.getD ((j+1)*g) false=alphaGroup i u v c (labels N)
  rw [lab,Nat.succ_mul]
  exact pad_block _ _ u v i c (j*g) distinct ann fresh (dvd_mul_left _ _) full

private theorem lemma92AnnotationLevels_root_annotations (F : GroupHash) (P T : List ℕ) :
    let L:=lvl (build F P T) 0
    Follows (labels L.P) L.AP ∧ Follows (labels L.T) L.AT := by
  let P0:=ParseTree.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true)
  let T0:=T.map (fun a => ParseTree.base (.sym a) true)
  let L:=lvl (build F P T) 0
  have core : Core L 1 P0 T0 (false::List.replicate (P.length+1) true)
      (List.replicate (T.length+1) true) [] [] := by
    unfold L build
    rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl
  change Follows (labels L.P) L.AP ∧ Follows (labels L.T) L.AT
  rw [core.pat,core.pbits,core.txt,core.tbits]
  constructor
  · intro x pos fit
    cases x with
    | zero => omega
    | succ j =>
      have hb : j< P.length+1 := by simpa [P0,labels] using fit
      cases j with
      | zero => simp [P0,labels,ParseTree.label,alphaOf,List.getD]
      | succ j =>
        simp [P0,labels,ParseTree.label,List.getD_eq_getElem?_getD,hb,alphaOf]
  · intro x pos fit
    have hb : x≤ T.length := by simpa [T0,labels] using fit
    simp [T0,labels,ParseTree.label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show x-1< T.length by omega),
      show x< T.length+1 by omega,alphaOf]

theorem level_follows {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) :
    let B:=seededBuild P T ω
    ∀ i ≤ topIndex B, Follows (labels (lvl B i).P) (lvl B i).AP ∧ Follows (labels (lvl B i).T) (lvl B i).AT := by
  let B:=seededBuild P T ω
  dsimp only
  intro i
  induction i with
  | zero => intro _; exact lemma92AnnotationLevels_root_annotations (seededF ω) (rawStr P) (rawStr T)
  | succ i ih =>
    intro fit
    change i+1≤ topIndex B at fit
    have hi : i< topIndex B := by omega
    let L:=lvl B i
    let D:=lvl B (i+1)
    have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) i hi
    change Adjacent (seededF ω) L D at adj
    have sh:=reachable_shape (seededF ω) (rawStr P) (rawStr T) i hi.le
    obtain ⟨pa,ta⟩:=ih hi.le
    change Follows (labels D.P) D.AP ∧ Follows (labels D.T) D.AT
    rw [adj.next.pat,adj.next.pbits,adj.next.txt,adj.next.tbits]
    exact ⟨group_follows ω L.P L.AP L.u L.v L.c L.i L.w adj.distinct (sh.1.noMarkers _) pa,
      group_follows ω L.T L.AT L.u L.v L.c L.i L.w adj.distinct (sh.2.noMarkers _) ta⟩

end ExactPatternStream.AnnotationProof
end

/- Stage.OnlineGroup -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

namespace LevelEvent

@[simp] theorem leaves_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap leaf? = x::xs.filterMap leaf? := rfl
@[simp] theorem leaves_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap leaf? = xs.filterMap leaf? := rfl
@[simp] theorem done_cons_leaf (x : L) (xs : List (LevelEvent L α)) :
    (leaf x::xs).filterMap done? = xs.filterMap done? := rfl
@[simp] theorem done_cons_done (a : α) (xs : List (LevelEvent L α)) :
    (done a::xs).filterMap done? = a::xs.filterMap done? := rfl
end LevelEvent

theorem groupFeed_append (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (P X : List (LevelEvent L α)) :
    let p := groupFeed c init step finish r d P
    let x := groupFeed c init step finish p.2.1 p.2.2 X
    groupFeed c init step finish r d (P++X) = (p.1++x.1,x.2) := by
  induction P generalizing r d with
  | nil => simp [groupFeed]
  | cons e P ih =>
    cases e with
    | leaf a => simp [groupFeed,ih]
    | done a => cases r <;> simp [groupFeed,ih]

theorem groupFeed_leaves (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (es : List (LevelEvent L α)) :
    (groupFeed c init step finish r d es).1.filterMap LevelEvent.leaf? =
      es.filterMap LevelEvent.leaf? := by
  induction es generalizing r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => simp [groupFeed, LevelEvent.leaf?, ih]
    | done a => cases r <;> simp [groupFeed, LevelEvent.leaf?, ih]

theorem groupFeed_completions (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (es : List (LevelEvent L α)) :
    let p := groupFeed c init step finish r d es
    (p.1.filterMap LevelEvent.done?, p.2) =
      groupLabels c init step finish r d (es.filterMap LevelEvent.done?) := by
  induction es generalizing r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => simpa [groupFeed,LevelEvent.done?] using ih r d
    | done a =>
      cases r with
      | succ r => simpa [groupFeed,groupLabels,LevelEvent.done?] using ih r (step d a)
      | zero =>
        have h := ih (c+1) init
        simp only [groupFeed,groupLabels,List.filterMap_cons,LevelEvent.done?]
        rw [←h]

private theorem lemma92OnlineGroup_group_quiet (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (r : ℕ) (d : δ) (X T : List α) (len : X.length≤ r) :
    groupLabels c init step finish r d (X++T) =
      groupLabels c init step finish (r-X.length) (X.foldl step d) T := by
  induction X generalizing r d with
  | nil => simp
  | cons a X ih =>
    cases r with
    | zero => simp at len
    | succ r =>
      simp only [List.cons_append,groupLabels,List.length_cons,List.foldl_cons,Nat.succ_sub_succ]
      apply ih
      simpa using len

private theorem lemma92OnlineGroup_group_full (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (X T : List α) (len : X.length=c+2) :
    groupLabels c init step finish (c+1) init (X++T) =
      let tail := groupLabels c init step finish (c+1) init T
      (finish (X.foldl step init)::tail.1,tail.2) := by
  induction X using List.reverseRecOn with
  | nil => simp at len
  | append_singleton X a =>
    have hx : X.length=c+1 := by simp at len; omega
    rw [List.append_assoc,lemma92OnlineGroup_group_quiet _ _ _ _ _ _ X _ (by omega)]
    simp [hx,groupLabels]

private theorem lemma92OnlineGroup_group_cover (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (cs : List (List α)) (R : List α) (full : ∀ X∈cs, X.length=c+2) (short : R.length< c+2) :
    groupLabels c init step finish (c+1) init (cs.flatten++R) =
      (cs.map (fun X => finish (X.foldl step init)), c+1-R.length, R.foldl step init) := by
  induction cs with
  | nil =>
    have h := lemma92OnlineGroup_group_quiet c init step finish (c+1) init R [] (by omega)
    simpa [groupLabels] using h
  | cons X cs ih =>
    rw [List.flatten_cons,List.append_assoc,lemma92OnlineGroup_group_full _ _ _ _ _ _ (full X (.head _)),
      ih (fun Y hY => full Y (.tail _ hY))]
    rfl

theorem groupLabels_exact (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β) (S : List α) :
    let g := c+2
    let R := slice S ((S.length/g)*g) S.length
    groupLabels c init step finish (c+1) init S =
      (chunks (fun X => finish (X.foldl step init)) S g,c+1-R.length,R.foldl step init) := by
  let g := c+2
  let cs := chunks id S g
  let R := slice S ((S.length/g)*g) S.length
  have cover : cs.flatten++R=S := chunk_cover S g
  have hg : 0< g := by dsimp [g]; omega
  have fit := Nat.div_mul_le_self S.length g
  have rlen : R.length = S.length%g := by
    simp [R,slice,Nat.mod_eq_sub_div_mul]
  have short : R.length< c+2 := by rw [rlen]; exact Nat.mod_lt _ hg
  have full : ∀ X∈cs, X.length=c+2 := by
    intro X h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have endLe : (i+1)*g≤ S.length :=
      (Nat.mul_le_mul_right g (List.mem_range.mp hi)).trans fit
    simp [slice,Nat.add_mul,g] at * <;> omega
  have e := lemma92OnlineGroup_group_cover c init step finish cs R full short
  rw [cover] at e
  simpa [cs,R,g,chunks,List.map_map,Function.comp_def] using e

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α β δ L : Type*}

private theorem lemma92OnlineTrace_forward_leaves (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (xs : List L) (es : List (LevelEvent L α)) (r : ℕ) (d : δ) :
    groupFeed c init step finish r d (xs.map LevelEvent.leaf ++ es) =
      let out := groupFeed c init step finish r d es
      (xs.map LevelEvent.leaf ++ out.1,out.2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [groupFeed,ih]

private theorem lemma92OnlineTrace_quiet_nodes (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (xs : List (TraceNode L α)) (es : List (LevelEvent L α)) (r : ℕ) (d : δ) (fit : xs.length≤ r) :
    groupFeed c init step finish r d (xs.flatMap nodeEvents ++ es) =
      let out := groupFeed c init step finish (r-xs.length) ((xs.map Prod.snd).foldl step d) es
      ((xs.flatMap Prod.fst).map LevelEvent.leaf ++ out.1,out.2) := by
  induction xs generalizing r d with
  | nil => simp
  | cons n xs ih =>
    cases r with
    | zero => simp at fit
    | succ r =>
      simp only [List.flatMap_cons,nodeEvents,List.append_assoc,List.singleton_append,
        List.length_cons,Nat.succ_sub_succ,List.map_cons,List.foldl_cons,List.map_append]
      rw [lemma92OnlineTrace_forward_leaves]
      simp only [List.cons_append,groupFeed]
      rw [ih r (step d n.2) (by simpa using fit)]

private theorem lemma92OnlineTrace_full_nodes (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (xs : List (TraceNode L α)) (es : List (LevelEvent L α)) (fit : xs.length=c+2) :
    groupFeed c init step finish (c+1) init (xs.flatMap nodeEvents ++ es) =
      let out := groupFeed c init step finish (c+1) init es
      (nodeEvents (groupedNode init step finish xs) ++ out.1,out.2) := by
  induction xs using List.reverseRecOn with
  | nil => simp at fit
  | append_singleton xs n =>
    have hx : xs.length=c+1 := by simp at fit; omega
    simp only [List.flatMap_append,List.flatMap_singleton,List.append_assoc]
    rw [lemma92OnlineTrace_quiet_nodes c init step finish xs _ _ _ hx.le]
    simp only [hx,Nat.sub_self,nodeEvents,List.append_assoc,List.singleton_append]
    rw [lemma92OnlineTrace_forward_leaves]
    simp [groupFeed,groupedNode,List.flatMap_append,List.map_append,List.foldl_append,List.append_assoc]

private theorem lemma92OnlineTrace_trace_cover (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (cs : List (List (TraceNode L α))) (R : List (TraceNode L α)) (ys : List L)
    (full : ∀ X∈cs, X.length=c+2) (short : R.length< c+2) :
    (groupFeed c init step finish (c+1) init (levelTrace (cs.flatten++R) ys)).1 =
      levelTrace (cs.map (groupedNode init step finish)) (R.flatMap Prod.fst++ys) := by
  induction cs with
  | nil =>
    simp only [List.flatten_nil,List.nil_append,List.map_nil,levelTrace,List.flatMap_nil]
    rw [lemma92OnlineTrace_quiet_nodes _ _ _ _ _ _ _ _ (by omega)]
    have he := lemma92OnlineTrace_forward_leaves c init step finish ys ([] : List (LevelEvent L α))
      (c+1-R.length) ((R.map Prod.snd).foldl step init)
    simp [groupFeed] at he
    rw [he]
    simp
  | cons X cs ih =>
    change (groupFeed _ _ _ _ _ _ (((X++cs.flatten)++R).flatMap nodeEvents++_)).1=_
    simp only [List.flatMap_append,List.append_assoc]
    rw [lemma92OnlineTrace_full_nodes _ _ _ _ _ _ (full X (.head _))]
    have ht := ih (fun Y hY => full Y (.tail _ hY))
    simp only [levelTrace,List.flatMap_append,List.append_assoc] at ht
    simp [levelTrace,List.append_assoc,ht]

theorem groupTrace_exact (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (nodes : List (TraceNode L α)) (trailing : List L) :
    let g:=c+2
    let R:=slice nodes ((nodes.length/g)*g) nodes.length
    (groupFeed c init step finish (c+1) init (levelTrace nodes trailing)).1 =
      levelTrace (chunks (groupedNode init step finish) nodes g) (R.flatMap Prod.fst++trailing) := by
  let g:=c+2
  let cs:=chunks id nodes g
  let R:=slice nodes ((nodes.length/g)*g) nodes.length
  have cover : cs.flatten++R=nodes := chunk_cover nodes g
  have hg : 0< g := by dsimp [g]; omega
  have fit := Nat.div_mul_le_self nodes.length g
  have short : R.length< c+2 := by
    have len : R.length=nodes.length%g := by simp [R,slice,Nat.mod_eq_sub_div_mul]
    rw [len]; exact Nat.mod_lt _ hg
  have full : ∀ X∈cs,X.length=c+2 := by
    intro X h
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
    have e := (Nat.mul_le_mul_right g (List.mem_range.mp hi)).trans fit
    simp [slice,Nat.add_mul,g] at * <;> omega
  have h:=lemma92OnlineTrace_trace_cover c init step finish cs R trailing full short
  rw [cover] at h
  simpa [cs,g,R,chunks,List.map_map,Function.comp_def] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.ClogRAM -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem signed_compare {w : ℕ} (x y : BitVec w)
    (hx : 2*x.toNat<2^w) (hy : 2*y.toNat<2^w) :
    (x-y).msb=decide (x.toNat< y.toNat) := by
  by_cases lt : x.toNat< y.toNat
  · rw [decide_eq_true lt,BitVec.msb_eq_true_iff_two_mul_ge,BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false lt,BitVec.msb_eq_false_iff_two_mul_lt,
      BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using lt)]
    omega

end ExactPatternStream.MachineProof
end

/- Stage.TriggerWeight -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem wt_add (L R : List Leaf) : wt (L++R)=wt L+wt R := by simp [wt]

theorem forest_append (S T : List ParseTree) : forestWeight (S++T)=forestWeight S+forestWeight T := by
  rw [forestWeight,leaves_append,wt_add]; rfl

end ExactPatternStream.SoundProof
end

/- Stage.CounterSpace -/
section
namespace ExactPatternStream.CounterProof
open ExactPatternStream

private theorem lemma92CounterSpace_clog_cost {r : ℕ} (hr : 2≤ r) :
    (Nat.clog 2 r+1:ℕ) ≤ 3 * Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have h1 : 1≤ Real.logb 2 r := by
    simpa [Real.logb_self_eq_one h2] using
      Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤ r by exact_mod_cast hr)
  have hn : Nat.clog 2 r≤ Nat.log 2 r+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) r).le
  have hc : (Nat.clog 2 r:ℝ)≤(Nat.log 2 r:ℝ)+1 := by exact_mod_cast hn
  have hl : (Nat.log 2 r:ℝ)≤ Real.logb 2 r := by simpa using Real.natLog_le_logb r 2
  push_cast
  linarith

theorem bit_bound {k r N : ℕ} (hk : 1≤ k) (hr : 2≤ r) (hN : 4≤ N) :
    (((Nat.clog 2 r+1)*slotBits k N:ℕ):ℝ) ≤
      12*((k:ℝ)+Real.logb 2 (Real.logb 2 N))*Real.logb 2 r := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hlogN : 2≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hc : Nat.clog 2 (Nat.log 2 N+1)≤ Nat.log 2 (Nat.log 2 N)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 N))
  have hcast : (Nat.clog 2 (Nat.log 2 N+1):ℝ)≤(Nat.log 2 (Nat.log 2 N):ℝ)+1 := by exact_mod_cast hc
  have hinner : (Nat.log 2 N:ℝ)≤ Real.logb 2 N := by simpa using Real.natLog_le_logb N 2
  have houter : (Nat.log 2 (Nat.log 2 N):ℝ)≤ Real.logb 2 (Real.logb 2 N) := by
    calc
      _ ≤ Real.logb 2 (Nat.log 2 N:ℝ) := by simpa using Real.natLog_le_logb (Nat.log 2 N) 2
      _ ≤ _ := Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0< Nat.log 2 N by omega)) hinner
  have houter0 : 0≤ Real.logb 2 (Real.logb 2 N) :=
    (show 0≤(Nat.log 2 (Nat.log 2 N):ℝ) by positivity).trans houter
  have hk' : (1:ℝ)≤ k := by exact_mod_cast hk
  have hs : (slotBits k N:ℝ)≤4*((k:ℝ)+Real.logb 2 (Real.logb 2 N)) := by
    unfold slotBits
    push_cast
    linarith
  have ht := lemma92CounterSpace_clog_cost hr
  rw [Nat.cast_mul]
  calc
    _ ≤ (3*Real.logb 2 r)*(4*((k:ℝ)+Real.logb 2 (Real.logb 2 N))) :=
      mul_le_mul ht hs (by positivity) (by linarith [show (0:ℝ)≤(Nat.clog 2 r+1:ℕ) by positivity])
    _ = _ := by ring

theorem counters : ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    (∀ zs : List (ℕ × ℕ), 2 ≤ zs.length → (∀ z ∈ zs, IsCounter k z) →
      IsCounter k (sumK k zs) ∧
      val (sumK k zs) ≤ (zs.map val).sum ∧
      ((zs.map val).sum : ℝ) ≤
        Real.exp ((Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) * (val (sumK k zs) : ℝ) ∧
      ∀ (xs : List ℝ) (θ : ℝ),
        List.Forall₂ (fun z x => (val z : ℝ) ≤ x ∧ x ≤ Real.exp θ * (val z : ℝ)) zs xs →
        (val (sumK k zs) : ℝ) ≤ xs.sum ∧
          xs.sum ≤ Real.exp (θ + (Nat.clog 2 zs.length : ℝ) * (2 : ℝ)⁻¹ ^ k) *
            (val (sumK k zs) : ℝ)) ∧
    ∀ r N : ℕ, 2 ≤ r → 4 ≤ N →
      ∃ ev : Evaluator Unit (ℕ × ℕ) (ℕ × ℕ),
        (ev.bits : ℝ) ≤ K * ((k : ℝ) + Real.logb 2 (Real.logb 2 N)) * Real.logb 2 r ∧
        ∀ zs : List (ℕ × ℕ), zs.length = r → (∀ z ∈ zs, IsCounter k z) →
          (zs.map val).sum ≤ N → ev.run () zs = sumK k zs := by
  refine ⟨12,?_⟩
  intro k hk
  constructor
  · intro zs _ hv
    obtain ⟨h1,h2,h3⟩ := sum_spec k zs hv
    exact ⟨h1,h2,h3,sum_propagation k zs hv⟩
  · intro r N hr hN
    obtain ⟨ev,hbits,hrun⟩ := counter_reader k r N
    exact ⟨ev,hbits ▸ bit_bound hk hr hN,hrun⟩

end ExactPatternStream.CounterProof
end

/- Stage.WeightInvariant -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream

private theorem lemma92WeightInvariant_padding_ok (σ m d i w : ℕ) : Accurate σ m d (.padding i w) := by
  simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val]

private theorem lemma92WeightInvariant_base_ok (σ m : ℕ) (l : Leaf) (a : Bool) : Accurate σ m 0 (.base l a) := by
  cases l <;> simp [Accurate,ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val,
     Nat.one_lt_two_pow_iff]

private theorem lemma92WeightInvariant_expanded_ok {σ m d : ℕ} (S : List ParseTree) (ρ : ℕ → ℕ) (i w : ℕ)
    (h : ∀ z∈S, Accurate σ m d z) : ∀ z∈expand S ρ (.padding i w), Accurate σ m d z := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact lemma92WeightInvariant_padding_ok ..

private theorem lemma92WeightInvariant_wt_append (x y : List Leaf) : wt (x++y)=wt x+wt y := by simp [wt]

private theorem lemma92WeightInvariant_wt_children (zs : List (Bool×ParseTree)) :
    wt (ParseTree.leavesChildren zs)=(zs.map (fun z => wt z.2.leaves)).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases z
    simp [ParseTree.leavesChildren,lemma92WeightInvariant_wt_append,ih]

private theorem lemma92WeightInvariant_parent_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (d i c : ℕ)
    (u v : Label) (G : List (Bool×ParseTree)) (hlen : G.length=c+2)
    (h : ∀ z∈G, Accurate σ m d z.2) :
    Accurate σ m (d+Nat.clog 2 (c+2)) (parentNode (seededF ω) i u v c G) := by
  let k := kCnt σ m
  let zs := G.map fun z => cntOf σ m z.2.label
  let xs := G.map fun z => (wt z.2.leaves:ℝ)
  have hz : zs.length=c+2 := by simpa [zs] using hlen
  have hcnt : ∀ z∈zs, IsCounter k z := by
    intro z hmem
    rcases List.mem_map.mp hmem with ⟨a,ha,rfl⟩
    exact (h a ha).1
  have hre : List.Forall₂ (fun z x => (val z:ℝ)≤ x ∧ x≤ Real.exp ((d:ℝ)*(2:ℝ)⁻¹^k)*(val z:ℝ)) zs xs := by
    dsimp [zs,xs]
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun a ha => (h a ha).2
  obtain ⟨_,h7⟩ := ExactPatternStream.CounterProof.counters
  obtain ⟨hnorm,_,_,hp⟩ := (h7 k hk).1 zs (by omega) hcnt
  have hs := hp xs ((d:ℝ)*(2:ℝ)⁻¹^k) hre
  have hwt : (wt (parentNode (seededF ω) i u v c G).leaves:ℝ)=xs.sum := by
    change (wt (ParseTree.leavesChildren G):ℝ)=_
    rw [lemma92WeightInvariant_wt_children]
    simp [xs,Function.comp_def]
  have hc : cntOf σ m (parentNode (seededF ω) i u v c G).label = sumK k zs := by
    simp [parentNode,seededF,ParseTree.label,cntOf,zs,k,List.map_map,Function.comp_def]
  unfold Accurate
  dsimp only
  rw [hc,hwt]
  refine ⟨hnorm,hs.1,?_⟩
  simpa only [hz,Nat.cast_add,add_mul] using hs.2

theorem parents_ok {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (d i w : ℕ) (u : Label)
    (c : ℕ) (v : Label) (S : List ParseTree) (A : List Bool) (h : ∀ z∈S, Accurate σ m d z) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1, Accurate σ m (d+Nat.clog 2 (c+2)) z := by
  let ls := labels S
  let H := expand S (padRho ls A u c v) (.padding i w)
  let Z := (pad ls A u c v (.marker i)).2.zip H
  let g := c+2
  intro z hz
  change z∈(List.range (Z.length/g)).map (fun j =>
    parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  simp only [List.mem_range] at hj
  have hspan : (j+1)*g≤ Z.length :=
    (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  apply lemma92WeightInvariant_parent_ok ω hk
  · simp only [slice,List.length_take,List.length_drop]
    dsimp [g] at *
    rw [Nat.add_mul,one_mul] at *
    omega
  · intro y hy
    have hz := List.mem_of_mem_drop (List.mem_of_mem_take hy)
    have hh : y.2∈H := by
      exact (List.of_mem_zip hz).2
    exact lemma92WeightInvariant_expanded_ok S _ i w h _ hh

theorem levels_accurate {σ m : ℕ} (ω : Seeds σ m) (hk : 1≤ kCnt σ m) (fuel i w d : ℕ)
    (P : List ParseTree) (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hp : ∀ z∈P, Accurate σ m d z) (ht : ∀ z∈T, Accurate σ m d z) :
    let B := buildFrom (seededF ω) fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (∀ z∈(lvl B j).P, Accurate σ m (d+cost B j) z) ∧
      ∀ z∈(lvl B j).T, Accurate σ m (d+cost B j) z := by
  dsimp only
  induction fuel generalizing i w d P AP T AT RP RT sP sT with
  | zero =>
    intro j hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    simpa [buildFrom,lvl,lastLevel,cost_zero] using And.intro hp ht
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h1 h2
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      have hj' : j=0 := by simpa using hj
      subst j
      simpa [lvl,lastLevel,cost_zero] using And.intro hp ht
    · intro j hj
      cases j with
      | zero => simpa [cost_zero,lvl,List.getD] using And.intro hp ht
      | succ j =>
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj
        have hh := ih _ _ _ _ _ _ _ _ _ _ _ (parents_ok ω hk d i w _ _ _ P AP hp)
          (parents_ok ω hk d i w _ _ _ T AT ht) j hj
        simpa only [cost_tail,← Nat.add_assoc,lvl,List.getD,List.getElem?_cons_succ] using hh

theorem initial_ok (σ m : ℕ) (P T : List ℕ) :
    (∀ z∈(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)), Accurate σ m 0 z) ∧
    ∀ z∈T.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
  have h (S : List ℕ) : ∀ z∈S.map (fun a => ParseTree.base (.sym a) true), Accurate σ m 0 z := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact lemma92WeightInvariant_base_ok ..
  refine ⟨?_,h T⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact lemma92WeightInvariant_base_ok ..
  · exact h P z hz

end ExactPatternStream.WeightProof
end

/- Stage.ReverseGeometry -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem parent_facts (F : GroupHash) (L D : Level) (h : Adjacent F L D) : ParentFacts L D := by
  let Z:=payload L.P L.AP L.i L.w L.u L.c L.v
  let W:=payload L.T L.AT L.i L.w L.u L.c L.v
  let f:=parentNode F L.i L.u L.v L.c
  obtain ⟨_,hlenZ,hz⟩:=payload_spec L.P L.AP L.i L.w L.u L.c L.v h.distinct
  obtain ⟨_,hlenW,hw⟩:=payload_spec L.T L.AT L.i L.w L.u L.c L.v h.distinct
  change Z.length=(pforest L).length at hlenZ
  change W.length=(tforest L).length at hlenW
  change Z.map Prod.snd=pforest L at hz
  change W.map Prod.snd=tforest L at hw
  obtain ⟨hp,ht,hA,hC,hsp,hst,hwidth⟩:=h.next
  change D.P=chunks f Z L.g at hp
  change D.T=chunks f W L.g at ht
  change D.stackP=tailNodes Z L.g++L.stackP at hsp
  change D.stackT=tailNodes W L.g++L.stackT at hst
  have tail : tailNodes Z L.g=rightPart L := by simp [rightPart,pcut,←hz,tailNodes,slice]
  have cover:=covered_leaves F L.i L.u L.v L.c W
  change leavesOf (chunks f W L.g)++leavesOf (tailNodes W L.g)=leavesOf (W.map Prod.snd) at cover
  rw [hw] at cover
  constructor
  · rw [hp]; simp [chunks,hlenZ]
  · rw [ht]; simp [chunks,hlenW]
  · exact hwidth
  · simp only [Level.Res,hsp,tail,leaves_append]
  · simp only [Level.Tbar,ht,hst,leaves_append,←List.append_assoc,cover]
  · change D.AT=groupedBits _ (W.length/L.g) L.g at hC
    rwa [hlenW] at hC

end ExactPatternStream.SoundProof
end

/- Stage.FirstAndErasure -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem erase_group (F : GroupHash) (S RP : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) :
    let G:=padGroup F i w u c v S C
    erase (leavesOf (G.2.2.2.2.1 ++ (G.2.2.2.2.2.2++RP))) .hash=erase (leavesOf (S++RP)) .hash := by
  let Z:=payload S C i w u c v
  let r:=padRho (labels S) C u c v
  let H:=paddedNodes S C i w u c v
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels S) C u c v <;> simp [padShift]
  have he:=erased_prefix S r (rho_strict ..) h0 i w S.length le_rfl
  have hh : (expand S r (.padding i w)).length=r S.length := by simp [expand]
  rw [←hh,List.take_length,List.take_length] at he
  have hc:=covered_leaves F i u v c Z
  rw [hz] at hc
  dsimp only
  rw [leaves_append,leaves_append,←List.append_assoc]
  change erase ((leavesOf (chunks _ Z _)++leavesOf (tailNodes Z _))++leavesOf RP) .hash=_
  change leavesOf (chunks (parentNode F i u v c) Z (c+2))++leavesOf (tailNodes Z (c+2))=leavesOf H at hc
  rw [hc,leaves_append]
  change erase ((leavesOf (expand S r (.padding i w)))++leavesOf RP) .hash=_
  simpa only [erase,List.filter_append] using congrArg (· ++ erase (leavesOf RP) .hash) he

private theorem lemma92FirstAndErasure_fixed_before (r : ℕ→ℕ) (hr : StrictMono r) {k g : ℕ} (hf : r g=g) (hk : k≤ g) :
    r k=k := by
  have h:=hr.add_le_nat (g-k) k
  rw [Nat.sub_add_cancel hk,hf] at h
  have hlow : k≤ r k := hr.le_apply
  omega

theorem first_payload (F : GroupHash) (S : List ParseTree) (C : List Bool) (i w c : ℕ) (u v : Label)
    (hne : u≠v) (hg : c+2≤ S.length) (hf : padRho (labels S) C u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v S C
    G.2.2.2.2.1.head?.map ParseTree.leaves=some (leavesOf (S.take (c+2))) := by
  let g:=c+2
  let Z:=payload S C i w u c v
  let H:=paddedNodes S C i w u c v
  let r:=padRho (labels S) C u c v
  change g≤ S.length at hg
  have hr : StrictMono r := rho_strict ..
  have hH : H.length=r S.length := by simp [H,paddedNodes,expand,r]
  have hz:= (payload_spec S C i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hf
  have hmax := hr.monotone hg
  rw [hf,←hH] at hmax
  have hzg : g≤ Z.length := by simpa [←hz] using hmax
  have qpos : 0< Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hzg)
  have inherit : H.take g=S.take g := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hmax,Nat.min_eq_left hg])
    intro k hk _
    have hkg : k< g := (List.length_take_le ..).trans_lt' hk
    have hks : k< S.length := hkg.trans_le hg
    have hkh : k< H.length := hkg.trans_le hmax
    have e:=expand_eq S r (.padding i w) hr hks
    rw [lemma92FirstAndErasure_fixed_before r hr hf hkg.le] at e
    change H.getD k (.padding i w)=S.getD k (.padding i w) at e
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hks,List.getElem?_eq_getElem hkh] using e
  have hmap : (Z.take g).map Prod.snd=S.take g := by rw [List.map_take,hz,inherit]
  change ((chunks (parentNode F i u v c) Z g).head?.map ParseTree.leaves)=_
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa [chunks] using qpos),Option.map_some]
  simp only [chunks,List.getElem_map,List.getElem_range,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    slice,List.drop_zero,Nat.sub_zero,parent_leaves,hmap]
  rfl

private theorem lemma92FirstAndErasure_prior_cons (L : Level) (B : List Level) (j : ℕ) :
    priorTriggers (L::B) (j+1)=L.V'++priorTriggers B j := by
  simp [priorTriggers,List.range_succ_eq_map,List.flatMap_map,Function.comp_def,lvl,List.getD]

private theorem lemma92FirstAndErasure_now {S V RP RT : List ParseTree} {A : List Bool} (L : Level) (B : List Level)
    (hp : L.P=S) (ht : L.T=V) (ha : L.AP=A) (hrp : L.stackP=RP) (hrt : L.stackT=RT)
    {guard : List Leaf} (hguard : S.head?.map ParseTree.leaves=some guard) (hactive : A.getD 1 false=true) :
    History (L::B) 0 guard (erase (leavesOf (S++RP)) .hash) (erase (leavesOf (V++RT)) .hash) := by
  constructor
  · simpa [priorTriggers,lvl,List.getD,hp] using hguard
  · change erase (leavesOf (L.P++L.stackP)) .hash=_; rw [hp,hrp]
  · change erase (leavesOf (L.T++L.stackT)) .hash=_; rw [ht,hrt]
  · exact ha ▸ hactive

private theorem lemma92FirstAndErasure_all_history (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (guard : List Leaf) (hguard : P.head?.map ParseTree.leaves=some guard)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< B.length, History B j guard (erase (leavesOf (P++sP)) .hash) (erase (leavesOf (T++sT)) .hash) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT guard with
  | zero =>
    intro j hj; have : j=0 := by simpa [buildFrom] using hj
    subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have : j=0 := by simpa using hj
      subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
    · intro j hj; have : j=0 := by simpa using hj
      subst j; exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
    · obtain ⟨hne,hg,hfirst,hzero,hone⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero => exact lemma92FirstAndErasure_now _ _ rfl rfl rfl rfl rfl hguard h1
      | succ j =>
        let u:=(labels P).getD 1 default
        let c:=runLength (labels P) u
        let v:=(labels P).getD (c+1) default
        let g:=c+2
        have e:=first_payload F P A i w c u v hne hg hfirst
        have head : leavesOf (P.take g)=guard++leavesOf (slice P 1 g) := by
          rw [prefix_split P 1 g (by dsimp [g]; omega),leaves_append]
          congr 1
          cases P with
          | nil => simp at hguard
          | cons p ps => simpa [leavesOf] using hguard
        rw [head] at e
        obtain ⟨hb,hp,ht,ha⟩:=ih _ _ _ _ _ _ _ _ _ _ _ e hzero hone j (Nat.lt_of_succ_lt_succ hj)
        refine ⟨?_,?_,?_,ha⟩
        · rw [lemma92FirstAndErasure_prior_cons,←List.append_assoc]; exact hb
        · exact hp.trans (erase_group F P sP A i w c u v hne)
        · exact ht.trans (erase_group F T sT C i w c u v hne)

theorem hierarchy_structure (F : GroupHash) (P T : List ℕ) (_hm : 1≤ P.length)
    (_hmn : P.length≤ T.length) (_hn : T.length≤2*P.length) :
    let B := build F P T
    ∀ i≤ topIndex B,
      let L := lvl B i
      L.P.head?.map ParseTree.leaves = some (Leaf.guard :: (List.range i).flatMap fun j => (lvl B j).V') ∧
        (erase L.Pbar Leaf.hash = (lvl B 0).Pbar ∧ erase L.Tbar Leaf.hash = (lvl B 0).Tbar) ∧
        (1< L.P.length → L.AP.getD 1 false=true) ∧
        ((∀ t∈L.P.drop 1, ∃ a, t.leaves.head?=some (Leaf.sym a)) ∧
          ∀ t∈L.T, ∃ a, t.leaves.head?=some (Leaf.sym a)) ∧
        (leavesOf L.stackP).length< L.w ∧ (leavesOf L.stackT).length< L.w := by
  dsimp only
  intro j hj
  let B:=build F P T
  let L:=lvl B j
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j< B.length := by change j≤ B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have baseTxt (S : List ℕ) : leavesOf (S.map (fun a => ParseTree.base (.sym a) true))=S.map Leaf.sym := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,ParseTree.leaves] using ih
  have clear (S : List ℕ) : erase (S.map Leaf.sym) .hash=S.map Leaf.sym := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [erase] using ih
  have hbase : (lvl B 0).Pbar=Leaf.guard :: P.map Leaf.sym ∧ (lvl B 0).Tbar=T.map Leaf.sym := by
    unfold B build; rw [buildFrom]; dsimp only
    split_ifs <;> constructor <;>
      change leavesOf (_++[])=_ <;> simp only [List.append_nil] <;>
      first | apply baseTxt | exact congrArg (Leaf.guard :: ·) (baseTxt P)
  have hs:=lemma92FirstAndErasure_all_history F (P.length+2) 0 1 _ _ _ _ [] [] [] [] [Leaf.guard] rfl rfl (by simp [List.getD]) j hj'
  obtain ⟨hp,hpe,hte,ha⟩:=hs
  obtain ⟨headsP,headsT,_⟩:=reachable_heads F P T j hj
  obtain ⟨widthP,widthT⟩:=reachable_shape F P T j hj
  refine ⟨hp,⟨?_,?_⟩,(fun _ => ha),⟨?_,?_⟩,widthP.remainder,widthT.remainder⟩
  · refine hpe.trans (Eq.trans ?_ hbase.1.symm)
    simp only [List.append_nil]
    change erase (Leaf.guard::leavesOf (P.map (fun a => ParseTree.base (.sym a) true))) .hash=Leaf.guard :: P.map Leaf.sym
    rw [baseTxt]; simp [erase,show (P.map Leaf.sym).filter (·≠Leaf.hash)=P.map Leaf.sym from clear P]
  · refine hte.trans (Eq.trans ?_ hbase.2.symm)
    simp only [List.append_nil,baseTxt,clear]
  · intro t ht
    obtain ⟨k,hk,eqn⟩:=List.getElem_of_mem ht
    simp only [List.getElem_drop] at eqn
    exact eqn ▸ headsP (1+k) (by simp only [List.length_drop] at hk; omega) (by omega)
  · intro t ht
    obtain ⟨k,hk,eqn⟩:=List.getElem_of_mem ht
    exact eqn ▸ headsT k hk (Nat.zero_le _)

end ExactPatternStream.SoundProof
end

/- Stage.HeavyCover -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem raw_text_weight (F : GroupHash) (P T : List ℕ) (hm : 1≤ P.length) (hmn : P.length≤ T.length)
    (hn : T.length≤2*P.length) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    wt (lvl (build F P T) j).Tbar=T.length := by
  let B:=build F P T
  obtain ⟨_,⟨_,ht⟩,_,_,_,_⟩:=hierarchy_structure F P T hm hmn hn j hj
  have eqw (s : List Leaf) : wt (erase s .hash)=wt s := by
    induction s with
    | nil => rfl
    | cons a xs ih => cases a <;> simpa [erase,wt] using ih
  have h:=congrArg wt ht
  rw [eqw] at h
  apply h.trans
  have raw (S : List ℕ) : wt (leavesOf (S.map fun a => ParseTree.base (.sym a) true))=S.length := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,wt,ParseTree.leaves] using ih
  unfold build; rw [buildFrom]; dsimp only
  split_ifs <;> change wt (leavesOf (List.map _ T++[]))=_ <;> rw [List.append_nil] <;> exact raw T

end ExactPatternStream.SoundProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (lvl B j).i=i+j ∧ j≤ fuel ∧ (lvl B j).P.length≤ P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤ topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤ P.length+2 ∧ (lvl B i).P.length≤ P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B< B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=lemma92LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

theorem level_width_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) j).w≤2^bigL σ P.length := by
  let B:=seededBuild P T ω
  have bound (r : ℕ) (hr : r≤ topIndex B) : (lvl B r).w≤2^WeightProof.cost B r := by
    induction r with
    | zero =>
      rw [WeightProof.cost_zero,pow_zero]
      dsimp [B,seededBuild,build]; rw [buildFrom]; dsimp only
      split_ifs <;> exact le_rfl
    | succ r ih =>
      have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) r (show r< topIndex B by omega)
      have wnext : (lvl B (r+1)).w=(lvl B r).w*(lvl B r).g :=(parent_facts _ _ _ adj).width
      rw [wnext,WeightProof.cost,Finset.sum_range_succ,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (Nat.le_pow_clog (by decide) _)
  exact (bound j hj).trans (Nat.pow_le_pow_right (by decide) (WeightProof.cost_bound P T ω hm hj))

end ExactPatternStream.SoundProof
end

/- Stage.OnlinePad -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

variable {α : Type*}

private theorem lemma92OnlinePad_residue_cast (c : ℕ) (z : ℤ) :
    ((padResidue c z).val : ℤ) = z % ((c:ℤ)+2) := by
  unfold padResidue
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by omega)

private theorem lemma92OnlinePad_residue_tick (c : ℕ) (z : ℤ) :
    padResidue c ((padResidue c z).val - (1:ℤ)) = padResidue c (z-1) := by
  apply Fin.ext
  rw [lemma92OnlinePad_residue_cast]
  simp [padResidue]

private theorem lemma92OnlinePad_quiet (c : ℕ) (marker : α) (hit : ℕ → Bool) (X rest : List α)
    (i : ℕ) (z : ℤ) (off : ∀ j, i ≤ j → j < i+X.length → hit j = false) :
    padSignals c marker hit i (padResidue c z) (X++rest) =
      lemma92OnlinePad_cat (X,List.replicate X.length false)
        (padSignals c marker hit (i+X.length) (padResidue c (z-X.length)) rest) := by
  induction X generalizing i z with
  | nil => simp [lemma92OnlinePad_cat]
  | cons a X ih =>
    have ho := off i le_rfl (by simp)
    simp only [List.cons_append, List.length_cons, padSignals, ho, padEmit, Bool.false_eq_true,
      ↓reduceIte, lemma92OnlinePad_residue_tick]
    rw [ih (i+1) (z-1) (by intro j h hj; apply off j <;> simp_all <;> omega)]
    rw [show i+1+X.length = i+(X.length+1) by omega,
        show z-1-↑X.length=z-↑(X.length+1) by push_cast; omega]
    simp [lemma92OnlinePad_cat,List.replicate_succ]

private theorem lemma92OnlinePad_residue_at_hit (c l : ℕ) :
    (padResidue c (-1-((l+c:ℕ):ℤ))).val = padCount c l := by
  unfold padResidue padCount
  rw [show -1-((l+c:ℕ):ℤ) = (1-(l:ℤ))-((c:ℤ)+2) by push_cast; omega]
  simp

private theorem lemma92OnlinePad_join_drop (S : List α) {i j : ℕ} (h : i≤ j) :
    slice S i j ++ S.drop j = S.drop i := by
  unfold slice
  simpa [List.drop_drop, show i+(j-i)=j by omega] using List.take_append_drop (j-i) (S.drop i)

private theorem lemma92OnlinePad_signals_loop (S : List α) (u v marker : α) (c prev : ℕ) (starts : List ℕ)
    (hit : ℕ → Bool)
    (sep : starts.Pairwise (fun x y => x+c+1≤ y))
    (ok : ∀ x∈starts, prev≤ x ∧ x+c+1≤ S.length ∧
      slice S x (x+c+1) = List.replicate c u ++ [v])
    (flags : ∀ j, prev≤ j → j< S.length → (hit j = true ↔ ∃ x∈starts, x+c=j)) :
    padSignals c marker hit prev (padResidue c (-1)) (S.drop prev) =
      padLoop S u c v marker prev starts := by
  induction starts generalizing prev with
  | nil =>
    have hq := lemma92OnlinePad_quiet c marker hit (S.drop prev) [] prev (-1) (by
      intro j hlo hhi
      have hb : j< S.length := by simp at hhi; omega
      simpa using (flags j hlo hb))
    have top : slice S prev S.length=S.drop prev := by
      unfold slice; apply List.take_of_length_le; simp
    simpa [lemma92OnlinePad_cat, padSignals, padLoop, top] using hq
  | cons x xs ih =>
    obtain ⟨lo,hi,word⟩ := ok x (.head _)
    obtain ⟨next,ord⟩ := List.pairwise_cons.mp sep
    let X := slice S prev x
    let W := X ++ List.replicate c u
    have lenX : X.length = x-prev := by simp [X,slice]; omega
    have lenW : W.length = x-prev+c := by simp [W,lenX]
    have split : S.drop prev = W ++ v :: S.drop (x+c+1) := by
      rw [←lemma92OnlinePad_join_drop S lo, ←lemma92OnlinePad_join_drop S (show x≤ x+c+1 by omega), word]
      simp [W,X,List.append_assoc]
    have off : ∀ j, prev≤ j → j< prev+W.length → hit j = false := by
      intro j lower upper
      simp only [lenW] at upper
      apply Bool.eq_false_iff.mpr
      intro on
      obtain ⟨y,mem,ey⟩ := (flags j lower (by omega)).mp on
      rcases List.mem_cons.mp mem with h|h
      · omega
      · have := next y h; omega
    have endidx : prev+W.length = x+c := by omega
    have on : hit (x+c)=true := (flags _ (by omega) (by omega)).mpr ⟨x,.head _,rfl⟩
    have tail := ih (x+c+1) ord (by
      intro y mem; exact ⟨next y mem,(ok y (.tail _ mem)).2⟩) (by
      intro j lower upper; rw [flags j (by omega) upper]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨y,h,hy⟩; rcases h with h|h
        · omega
        · exact ⟨y,h,hy⟩
      · rintro ⟨y,h,hy⟩; exact ⟨y,Or.inr h,hy⟩)
    rw [split, lemma92OnlinePad_quiet _ _ _ _ _ _ _ off, endidx, padSignals, on]
    simp only [padEmit, ↓reduceIte, tail]
    have count : (padResidue c (-1-↑W.length)).val = padCount c X.length := by
      rw [show W.length=X.length+c by simp [W],lemma92OnlinePad_residue_at_hit]
    rw [count]
    simp [padLoop,lemma92OnlinePad_cat,W,X,List.append_assoc,Nat.add_assoc]
    rw [←List.append_assoc,List.replicate_append_replicate]
    congr 2
    omega

theorem padSignals_eq_pad [DecidableEq α] (S : List α) (A : List Bool) (u v marker : α) (c : ℕ)
    (hne : u ≠ v) (hit : ℕ → Bool)
    (flags : ∀ j< S.length, hit j = true ↔ ∃ x∈trigOcc S A u c v, x+c=j) :
    let p := padSignals c marker hit 0 (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  have ord : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have loop := lemma92OnlinePad_signals_loop S u v marker c 0 _ hit
    (ord.imp_of_mem (fun hx hy hxy => ResidualProof.trigger_separation hne hx hy hxy))
    (by intro x hx; simp [trigOcc] at hx; exact ⟨Nat.zero_le _,by omega,hx.2.1⟩)
    (fun j _ => flags j)
  simp only [List.drop_zero] at loop
  simp [pad,loop]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePadReader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem readPadded_append (u v marker : Label) (c : ℕ) (P X : List Label)
    (q : TriggerState c) (r : Fin (c+2)) :
    let p := readPadded u v marker c q r P
    let state := P.foldl (padNext u v c) (q,r)
    let x := readPadded u v marker c state.1 state.2 X
    readPadded u v marker c q r (P++X) = (p.1++x.1,p.2++x.2) := by
  induction P generalizing q r with
  | nil => simp [readPadded]
  | cons a P ih =>
    simp only [List.cons_append,readPadded,List.foldl_cons]
    rw [ih]
    cases h : triggerHit u v c q a <;> simp [padNext,padEmit,h,List.append_assoc]

private theorem lemma92OnlinePadReader_slice_prefix (P R : List Label) {x j : ℕ} (h₁ : x≤ j) (h₂ : j≤ P.length) :
    slice (P++R) x j = slice P x j := by
  simp [slice, List.drop_append_of_le_length (show x≤ P.length by omega),
    List.take_append_of_le_length (show j-x ≤ (P.drop x).length by simp; omega)]

private theorem lemma92OnlinePadReader_active_prefix (P R : List Label) (A : List Bool) (u v : Label) (c x : ℕ)
    (fit : x+c+1≤ P.length) :
    x ∈ trigOcc (P++R) A u c v ↔ x ∈ trigOcc P A u c v := by
  have h₁ : x< P.length-c := by omega
  have h₂ : x< P.length+R.length-c := by omega
  simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq,List.length_append,
    lemma92OnlinePadReader_slice_prefix P R (by omega : x≤ x+c+1) fit,h₁,h₂]

private theorem lemma92OnlinePadReader_fullHits_iff (S : List Label) (A : List Bool) (u v : Label) (c j : ℕ) :
    lemma92OnlinePadReader_fullHits S A u v c j = true ↔ ∃ x ∈ trigOcc S A u c v, x+c=j := by simp [lemma92OnlinePadReader_fullHits]

private theorem lemma92OnlinePadReader_reader_signals (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (first : Bool) (P X : List Label) (r : Fin (c+2)) (whole : S=P++X)
    (ann : ∀ j ≤ S.length, A.getD j false = boundary first (S.take j)) :
    readPadded u v marker c (P.foldl (triggerRead u c) (triggerStart c first)) r X =
      padSignals c marker (lemma92OnlinePadReader_fullHits S A u v c) P.length r X := by
  induction X generalizing P r with
  | nil => rfl
  | cons a xs ih =>
    have decomp : S=(P++[a])++xs := by simp [whole,List.append_assoc]
    have e : triggerHit u v c (P.foldl (triggerRead u c) (triggerStart c first)) a =
        lemma92OnlinePadReader_fullHits S A u v c P.length := by
      apply Bool.eq_iff_iff.mpr
      rw [trigger_online P A u v a c first (by
        intro j hj
        rw [ann j (by simp [whole]; omega),whole,List.take_append_of_le_length hj]),
        lemma92OnlinePadReader_fullHits_iff]
      constructor
      · rintro ⟨x,hx,ex⟩
        rw [decomp]
        exact ⟨x,(lemma92OnlinePadReader_active_prefix (P++[a]) xs A u v c x (by simp; omega)).mpr hx,ex⟩
      · rintro ⟨x,hx,ex⟩
        rw [decomp] at hx
        exact ⟨x,(lemma92OnlinePadReader_active_prefix (P++[a]) xs A u v c x (by simp; omega)).mp hx,ex⟩
    simp only [padSignals,readPadded,e]
    have tail_eq := ih (P++[a]) (padEmit c marker a (lemma92OnlinePadReader_fullHits S A u v c P.length) r).2 decomp
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,
      List.length_nil,zero_add] at tail_eq
    rw [tail_eq]
    rfl

theorem readPadded_eq_pad (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (first : Bool) (hne : u≠v)
    (ann : ∀ j ≤ S.length, A.getD j false = boundary first (S.take j)) :
    let p := readPadded u v marker c (triggerStart c first) (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  have e := lemma92OnlinePadReader_reader_signals S A u v marker c first [] S (padResidue c (-1)) (by simp) ann
  simp only [List.foldl_nil, List.length_nil] at e
  dsimp only
  rw [e]
  exact padSignals_eq_pad S A u v marker c hne _ (fun j _ => lemma92OnlinePadReader_fullHits_iff S A u v c j)

theorem readPadded_of_following (S : List Label) (A : List Bool) (u v marker : Label)
    (c : ℕ) (hne : u≠v)
    (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default)) :
    let p := readPadded u v marker c (triggerStart c (A.getD 0 false)) (padResidue c (-1)) S
    (p.1,false::p.2) = pad S A u c v marker := by
  apply readPadded_eq_pad _ _ _ _ _ _ _ hne
  intro j hj
  cases j with
  | zero => simp [boundary]
  | succ j =>
    rw [follows (j+1) (by omega) hj]
    simp [boundary,List.getLast?_take,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j< S.length)]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineForward -/
section
namespace ExactPatternStream.ImplementationProof

variable {L : Type*}

private theorem lemma92OnlineForward_markerEvents_labels (item : L) (marker : Label) (n : ℕ) :
    ((markerEvents item marker n).filterMap LevelEvent.done?).map Prod.fst =
      List.replicate n marker := by
  induction n <;> simp [markerEvents,LevelEvent.done?,List.replicate_succ, *]

private theorem lemma92OnlineForward_markerEvents_bits (item : L) (marker : Label) (n : ℕ) :
    ((markerEvents item marker (n+1)).filterMap LevelEvent.done?).map Prod.snd =
      List.replicate n false ++ [true] := by
  induction n with
  | zero => simp [markerEvents,LevelEvent.done?]
  | succ n ih =>
    change false :: ((markerEvents item marker (n+1)).filterMap LevelEvent.done?).map Prod.snd = _
    rw [ih,List.replicate_succ]; rfl

private theorem lemma92OnlineForward_packet_correct (item : L) (marker a : Label) (c : ℕ) (r : Fin (c+2)) (hit : Bool) :
    let cs := (padPacket item marker a hit r.val).filterMap LevelEvent.done?
    (cs.map Prod.fst,cs.map Prod.snd)=(padEmit c marker a hit r).1 := by
  cases hit with
  | false => simp [padPacket,padEmit,LevelEvent.done?]
  | true =>
    simp only [padPacket,padEmit,↓reduceIte,List.filterMap_cons,LevelEvent.done?,
      List.map_cons,lemma92OnlineForward_markerEvents_labels]
    cases he : r.val with
    | zero => simp [markerEvents]
    | succ n => simp [lemma92OnlineForward_markerEvents_bits,List.replicate_succ]

theorem padForward_completions (u v marker : Label) (c : ℕ) (item : L)
    (q : TriggerState c) (r : Fin (c+2)) (es : List (LevelEvent L Label)) :
    let cs := (padForward u v marker c item q r es).filterMap LevelEvent.done?
    (cs.map Prod.fst,cs.map Prod.snd)=readPadded u v marker c q r (es.filterMap LevelEvent.done?) := by
  induction es generalizing q r with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x => simpa [padForward,LevelEvent.done?] using ih q r
    | done a =>
      have p := lemma92OnlineForward_packet_correct item marker a c r (triggerHit u v c q a)
      have t := ih (triggerRead u c q a) (padEmit c marker a (triggerHit u v c q a) r).2
      simp only [padForward,List.filterMap_append,List.map_append,List.filterMap_cons,LevelEvent.done?,
        readPadded]
      exact Prod.ext (congrArg₂ (· ++ ·) (congrArg Prod.fst p) (congrArg Prod.fst t))
        (congrArg₂ (· ++ ·) (congrArg Prod.snd p) (congrArg Prod.snd t))

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlinePadTrace -/
section
namespace ExactPatternStream.ImplementationProof

variable {L α : Type*}

private theorem lemma92OnlinePadTrace_leaves_commute (u v marker : Label) (c : ℕ) (item : L) (q : TriggerState c)
    (r : Fin (c+2)) (xs : List L) (es : List (LevelEvent L Label)) :
    padForward u v marker c item q r (xs.map LevelEvent.leaf ++ es) =
      xs.map LevelEvent.leaf ++ padForward u v marker c item q r es := by
  induction xs <;> simp [padForward, *]

private theorem lemma92OnlinePadTrace_markers_trace (item : L) (marker : Label) (n : ℕ) :
    (markerNodes item marker n).flatMap nodeEvents=markerEvents item marker n := by
  induction n <;> simp [markerNodes,markerEvents,nodeEvents, *]

private theorem lemma92OnlinePadTrace_packet_trace (item : L) (marker : Label) (n : TraceNode L Label) (hit : Bool) (k : ℕ) :
    (packetNodes item marker n hit k).flatMap nodeEvents =
      n.1.map LevelEvent.leaf ++ padPacket item marker n.2 hit k := by
  cases hit <;> simp [packetNodes,nodeEvents,padPacket,lemma92OnlinePadTrace_markers_trace,List.append_assoc]

theorem padTrace_exact (u v marker : Label) (c : ℕ) (item : L) (q : TriggerState c) (r : Fin (c+2))
    (nodes : List (TraceNode L Label)) (trailing : List L) :
    padForward u v marker c item q r (levelTrace nodes trailing) =
      levelTrace (paddedTraceNodes u v marker c item q r nodes) trailing := by
  induction nodes generalizing q r with
  | nil =>
    simpa [levelTrace,paddedTraceNodes,padForward] using lemma92OnlinePadTrace_leaves_commute u v marker c item q r trailing []
  | cons n ns ih =>
    simp only [paddedTraceNodes,levelTrace,List.flatMap_cons,List.flatMap_append,List.append_assoc,
      lemma92OnlinePadTrace_packet_trace,nodeEvents,List.singleton_append]
    rw [lemma92OnlinePadTrace_leaves_commute]
    simp only [List.cons_append,padForward]
    have h:=ih (triggerRead u c q n.2) (padEmit c marker n.2 (triggerHit u v c q n.2) r).2
    simpa [levelTrace,List.append_assoc] using h

@[simp] theorem trace_completions (nodes : List (TraceNode L α)) (trailing : List L) :
    (levelTrace nodes trailing).filterMap LevelEvent.done?=nodes.map Prod.snd := by
  have onlyLeaves (ys : List L) : (ys.map (LevelEvent.leaf (α:=α))).filterMap LevelEvent.done?=[] := by
    induction ys <;> simp [*]
  induction nodes with
  | nil => simp [levelTrace,onlyLeaves]
  | cons n ns ih =>
    have e : (nodeEvents n).filterMap LevelEvent.done?=[n.2] := by
      simp [nodeEvents,onlyLeaves,List.filterMap_append]
    simpa [levelTrace,List.append_assoc,List.filterMap_append,e] using congrArg (n.2 :: ·) ih

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetGroups -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof WeightProof

private theorem lemma92PackedBudgetGroups_erase_weight (S : List Leaf) : wt (erase S .hash)=wt S := by
  induction S with
  | nil => rfl
  | cons a s ih => cases a <;> simpa [wt,erase,List.filter_cons] using ih

private theorem lemma92PackedBudgetGroups_forest_sum (S : List ParseTree) :
    (S.map (fun t => wt t.leaves)).sum = forestWeight S := by
  induction S with
  | nil => rfl
  | cons t ts ih =>
    change wt t.leaves + _ = wt (t.leaves ++ leavesOf ts)
    rw [wt_add]
    exact congrArg (wt t.leaves + ·) ih

private theorem lemma92PackedBudgetGroups_expanded_counter {σ m d : ℕ} (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (ha : ∀ t∈S, Accurate σ m d t) {t : ParseTree} (ht : t∈expand S r (.padding i w)) :
    IsCounter (kCnt σ m) (cntOf σ m t.label) ∧ val (cntOf σ m t.label) ≤ wt t.leaves := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have hl := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at hl
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some]
    exact ⟨(ha _ (List.getElem_mem hl)).1,by exact_mod_cast (ha _ (List.getElem_mem hl)).2.1⟩
  · simp [ParseTree.label,ParseTree.leaves,cntOf,roundK,IsCounter,wt,val]

theorem payload_counter_domain {σ m d : ℕ} (S : List ParseTree) (A : List Bool)
    (i w c : ℕ) (u v : Label) (hne : u≠v) (ha : ∀ t∈S, Accurate σ m d t) (q : ℕ) :
    let Z := payload S A i w u c v
    let g := c+2
    let G := slice Z (q*g) ((q+1)*g)
    let zs := G.map (fun a => cntOf σ m a.2.label)
    (∀ z∈zs, IsCounter (kCnt σ m) z) ∧ (zs.map val).sum ≤ forestWeight S := by
  let Z := payload S A i w u c v
  let g := c+2
  let G := slice Z (q*g) ((q+1)*g)
  let H := paddedNodes S A i w u c v
  let r := padRho (labels S) A u c v
  have hmem {a : Bool×ParseTree} (ha' : a∈G) : a.2∈H :=
    (List.of_mem_zip (List.mem_of_mem_drop (List.mem_of_mem_take ha') : a∈Z)).2
  have hgood {a : Bool×ParseTree} (ha' : a∈G) := lemma92PackedBudgetGroups_expanded_counter S r i w ha (hmem ha')
  constructor
  · intro z hz
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hz
    exact (hgood ha').1
  · have hh : H.length=r S.length := by simp [H,paddedNodes,expand,r]
    have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels S) A u c v <;> simp [padShift]
    have he := erased_prefix S r (rho_strict ..) h0 i w S.length le_rfl
    have hmass : forestWeight H=forestWeight S := by
      have e := congrArg wt he
      change wt (erase (leavesOf (H.take (r S.length))) .hash) =
        wt (erase (leavesOf (S.take S.length)) .hash) at e
      simpa [← hh,forestWeight,lemma92PackedBudgetGroups_erase_weight] using e
    have hz : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
    have hslice : G.map Prod.snd= slice H (q*g) ((q+1)*g) := by
      simp [G,slice,← hz]
    have hle : forestWeight (G.map Prod.snd) ≤ forestWeight H := by
      rw [hslice,slice]
      let U := H.drop (q*g)
      have hsplit (X : List ParseTree) (b : ℕ) :
          forestWeight (X.take b)+forestWeight (X.drop b)=forestWeight X := by
        rw [←forest_append,List.take_append_drop]
      have h1 := hsplit H (q*g)
      have h2 := hsplit U ((q+1)*g-q*g)
      dsimp [U] at h2
      omega
    have compare (X : List (Bool×ParseTree))
        (bound : ∀ a∈X, val (cntOf σ m a.2.label) ≤ wt a.2.leaves) :
        (X.map (fun a => val (cntOf σ m a.2.label))).sum ≤
          (X.map (fun a => wt a.2.leaves)).sum := by
      induction X with
      | nil => rfl
      | cons a xs ih =>
        exact Nat.add_le_add (bound a (by simp)) (ih fun z hz => bound z (by simp [hz]))
    calc
      _ = (G.map (fun a => val (cntOf σ m a.2.label))).sum := by simp only [List.map_map,Function.comp_def] <;> rfl
      _ ≤ (G.map (fun a => wt a.2.leaves)).sum := compare G fun _ ha' => (hgood ha').2
      _ = forestWeight (G.map Prod.snd) := by simpa [List.map_map,Function.comp_def] using lemma92PackedBudgetGroups_forest_sum (G.map Prod.snd)
      _ ≤ _ := hle.trans hmass.le

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetReachable -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof WeightProof

private theorem lemma92PackedBudgetReachable_pattern_weight (F : GroupHash) (P T : List ℕ) (hm : 1≤ P.length)
    (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    wt (lvl (build F P T) j).Pbar=P.length := by
  obtain ⟨_,⟨hp,_⟩,_,_,_,_⟩ := hierarchy_structure F P T hm hmn hn j hj
  have eqw (s : List Leaf) : wt (erase s .hash)=wt s := by
    induction s with
    | nil => rfl
    | cons a xs ih => cases a <;> simpa [erase,wt] using ih
  have h := congrArg wt hp
  rw [eqw] at h
  apply h.trans
  have raw (S : List ℕ) : wt (leavesOf (S.map fun a => ParseTree.base (.sym a) true))=S.length := by
    induction S with
    | nil => rfl
    | cons x xs ih => simpa [leavesOf,wt,ParseTree.leaves] using ih
  unfold build; rw [buildFrom]; dsimp only
  split_ifs <;> change wt (leavesOf ((ParseTree.base .guard false :: _)++[]))=_ <;>
    rw [List.append_nil] <;> simpa [leavesOf,ParseTree.leaves,wt] using raw P

theorem reachable_payload_domain {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) (q : ℕ) :
    let L := lvl (seededBuild P T ω) j
    ∀ (S : List ParseTree) (A : List Bool), (S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT) →
      let zs := payloadCounterInputs σ P.length L S A q
      (∀ z∈zs, IsCounter (kCnt σ P.length) z) ∧ (zs.map val).sum≤ T.length := by
  let m := P.length
  let n := T.length
  let B := seededBuild P T ω
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤ kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  let L := lvl B j
  have hB : B≠[] := by apply buildFrom_ne_nil
  have hlast : topIndex B< B.length := by have := List.length_pos_iff.mpr hB; unfold topIndex; omega
  obtain ⟨hp,ht⟩ := initial_ok σ m (rawStr P) (rawStr T)
  have ha := levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _
    (false :: List.replicate ((rawStr P).length+1) true) _
    (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht j (hj.trans hlast)
  have hne : L.u≠L.v := (adjacent (seededF ω) (rawStr P) (rawStr T) j hj).distinct
  have hmn' : (rawStr P).length≤(rawStr T).length := by simpa [rawStr] using hmn
  have hm' : 1≤(rawStr P).length := by simpa [rawStr] using hm
  have hn' : (rawStr T).length≤2*(rawStr P).length := by simpa [rawStr] using hn
  have hmassP : forestWeight (L.P++L.stackP)=m := by
    simpa [L,B,m,seededBuild,rawStr,forestWeight,Level.Pbar] using
      lemma92PackedBudgetReachable_pattern_weight (seededF ω) (rawStr P) (rawStr T) hm' hmn' hn' j hj.le
  have hmassT : forestWeight (L.T++L.stackT)=n := by
    simpa [L,B,n,seededBuild,rawStr,forestWeight,Level.Tbar] using
      raw_text_weight (seededF ω) (rawStr P) (rawStr T) hm' hmn' hn' j hj.le
  rw [forest_append] at hmassP hmassT
  dsimp only
  intro S A hSA
  rcases hSA with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨hz,hw⟩ := payload_counter_domain L.P L.AP L.i L.w L.c L.u L.v hne ha.1 q
    refine ⟨hz,hw.trans ?_⟩
    dsimp [m] at hmassP; omega
  · obtain ⟨hz,hw⟩ := payload_counter_domain L.T L.AT L.i L.w L.c L.u L.v hne ha.2 q
    refine ⟨hz,hw.trans ?_⟩
    change _ ≤ n; omega

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineGroupBits -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {α δ β : Type*}

private theorem lemma92OnlineGroupBits_fold_groupBits (step : δ → α → δ) (init : δ) (first : Bool)
    (X : List (α×Bool)) :
    X.foldl (groupBitStep step) (init,first) =
      ((X.map Prod.fst).foldl step init,(X.getLast?.map Prod.snd).getD first) := by
  induction X using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp [List.foldl_append,groupBitStep,ih]

private theorem lemma92OnlineGroupBits_fullbit (S : List (α×Bool)) (g i : ℕ) (hg : 0< g)
    (hi : (i+1)*g≤ S.length) (first : Bool) :
    ((slice S (i*g) ((i+1)*g)).getLast?.map Prod.snd).getD false =
      (first::S.map Prod.snd).getD ((i+1)*g) false := by
  have he : (i+1)*g=i*g+g := by ring
  have pos : 0<(i+1)*g := by omega
  have len : (slice S (i*g) ((i+1)*g)).length=g := by simp [slice,he]; omega
  have hidx : g-1<(slice S (i*g) ((i+1)*g)).length := by omega
  have hidx' : (i+1)*g-1<(S.map Prod.snd).length := by simp; omega
  have next : (first::S.map Prod.snd).getD ((i+1)*g) false =
      (S.map Prod.snd).getD ((i+1)*g-1) false := by
    generalize (i+1)*g=k at pos ⊢
    cases k <;> simp_all
  rw [next,List.getLast?_eq_getElem?,len,List.getElem?_eq_getElem hidx]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx',slice,he,
    show i*g+(g-1)=i*g+g-1 by omega,List.getElem?_eq_getElem (by omega : i*g+g-1 < S.length)]

theorem groupLabels_eq_group (c : ℕ) (init : δ) (step : δ → α → δ) (finish : δ → β)
    (S : List (α×Bool)) (first : Bool) :
    let F := fun X : List α => finish (X.foldl step init)
    let p := groupLabels c (init,false) (groupBitStep step)
      (fun d => (finish d.1,d.2)) (c+1) (init,false) S
    let G := group (S.map Prod.fst) (first::S.map Prod.snd) c F
    p.1.map Prod.fst = G.1 ∧ first::p.1.map Prod.snd = G.2.1 ∧
      p.2.2.1 = G.2.2.foldl step init := by
  let g:=c+2
  let q:=S.length/g
  have hg : 0< g := by dsimp [g]; omega
  have fit (i : ℕ) (h : i< q) : (i+1)*g≤ S.length :=
    (Nat.mul_le_mul_right g h).trans (Nat.div_mul_le_self _ _)
  have smap (i j : ℕ) : (slice S i j).map Prod.fst=slice (S.map Prod.fst) i j := by
    simp [slice,List.map_take,List.map_drop]
  rw [groupLabels_exact]
  dsimp only
  simp only [group,chunks,List.length_map,List.map_map,Function.comp_apply,
    lemma92OnlineGroupBits_fold_groupBits,Prod.fst,Prod.snd]
  refine ⟨?_,?_,?_⟩
  · apply List.map_congr_left
    intro i _; simp [Function.comp_def,smap]
  · rw [List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Nat.zero_mul,List.getD_cons_zero,List.cons.injEq,true_and]
    apply List.map_congr_left
    intro i hi
    exact lemma92OnlineGroupBits_fullbit S g i hg (fit i (List.mem_range.mp hi)) first
  · rw [smap]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineLevel -/
section
namespace ExactPatternStream.ImplementationProof

variable {L δ β : Type*}

theorem runLevel_exact (u v marker : Label) (c : ℕ) (item : L)
    (init : δ) (step : δ → Label → δ) (finish : δ → β) (es : List (LevelEvent L Label))
    (A : List Bool) (hne : u≠v)
    (follows : ∀ j, 1≤ j → j≤(es.filterMap LevelEvent.done?).length →
      A.getD j false=alphaOf ((es.filterMap LevelEvent.done?).getD (j-1) default)) :
    let S := es.filterMap LevelEvent.done?
    let p := pad S A u c v marker
    let G := group p.1 p.2 c (fun X => finish (X.foldl step init))
    let e := runLevel u v marker c item (A.getD 0 false) init step finish es
    let done := e.1.filterMap LevelEvent.done?
    done.map Prod.fst=G.1 ∧ false::done.map Prod.snd=G.2.1 ∧ e.2.2.1=G.2.2.foldl step init ∧
      e.1.filterMap LevelEvent.leaf? =
        (padForward u v marker c item (triggerStart c (A.getD 0 false)) (padResidue c (-1)) es).filterMap
          LevelEvent.leaf? := by
  let first := A.getD 0 false
  let ps := padForward u v marker c item (triggerStart c first) (padResidue c (-1)) es
  let cs := ps.filterMap LevelEvent.done?
  let S := es.filterMap LevelEvent.done?
  have pe : (cs.map Prod.fst,false::cs.map Prod.snd)=pad S A u c v marker := by
    have ce := padForward_completions u v marker c item (triggerStart c first) (padResidue c (-1)) es
    have eqn := readPadded_of_following S A u v marker c hne follows
    change (cs.map Prod.fst,cs.map Prod.snd)=readPadded u v marker c (triggerStart c first)
      (padResidue c (-1)) S at ce
    rw [←ce] at eqn
    exact eqn
  have gs := groupFeed_completions c (init,false) (groupBitStep step)
    (fun d => (finish d.1,d.2)) (c+1) (init,false) ps
  have gg := groupLabels_eq_group c init step finish cs false
  dsimp only at gs gg ⊢
  rw [←pe]
  change ((groupFeed _ _ _ _ _ _ ps).1.filterMap LevelEvent.done?).map Prod.fst = _ ∧ _
  rw [←gs] at gg
  exact ⟨gg.1,gg.2.1,gg.2.2,groupFeed_leaves _ _ _ _ _ _ ps⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.FusedLevel -/
section
namespace ExactPatternStream.ImplementationProof
variable {I D B : Type}

private theorem lemma92FusedLevel_markers_last (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (marker : Label) (n : ℕ) (d : D) (bit : Bool) :
    groupFeed c (init,false) (groupBitStep step) (fun p=>(finish p.1,p.2))
      n (d,bit) (markerEvents item marker (n+1)) =
      (List.replicate (n+1) (.leaf item)++[.done (finish (addMarkers step marker (n+1) d),true)],
        c+1,(init,false)) := by
  induction n generalizing d bit with
  | zero => rfl
  | succ n ih =>
    have sub:=ih (step d marker) false
    change (LevelEvent.leaf item::(groupFeed c (init,false) (groupBitStep step) _
        n (step d marker,false) (markerEvents item marker (n+1))).1,
      (groupFeed c (init,false) (groupBitStep step) _
        n (step d marker,false) (markerEvents item marker (n+1))).2)=_
    rw [sub]
    rfl

theorem fused_packet_correct (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (marker a : Label) (hit : Bool) (r : ℕ) (d : D) (bit : Bool) :
    let p:=fusedPacket c init step finish marker a hit r d
    groupFeed c (init,false) (groupBitStep step) (fun q=>(finish q.1,q.2)) r (d,bit)
      (padPacket item marker a hit r)=(p.events item,p.remaining,p.state) := by
  cases hit with
  | false => cases r <;> rfl
  | true =>
    cases r with
    | zero => rfl
    | succ n => exact lemma92FusedLevel_markers_last c item init step finish marker n (step d a) false

theorem pad_reset (c : ℕ) : (padResidue c (-1)).val=c+1 := by
  change ((-1:ℤ)%((c:ℤ)+2)).toNat=c+1
  rw [show (-1:ℤ)=(c:ℤ)+1-((c:ℤ)+2) by ring,Int.sub_emod_right,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem fused_countdown (c : ℕ) (init : D) (step : D→Label→D) (finish : D→B)
    (marker a : Label) (hit : Bool) (r : Fin (c+2)) (d : D) :
    (fusedPacket c init step finish marker a hit r.val d).remaining=(padEmit c marker a hit r).2.val := by
  cases hit with
  | true => exact (pad_reset c).symm
  | false =>
    obtain ⟨n,hn⟩:=r
    cases n with
    | zero => exact (pad_reset c).symm
    | succ n =>
      change n=((((n+1:ℕ):ℤ)-1)%((c:ℤ)+2)).toNat
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega

theorem fused_read_correct (u v marker : Label) (c : ℕ) (item : I) (init : D) (step : D→Label→D)
    (finish : D→B) (q : TriggerState c) (r : Fin (c+2)) (d : D×Bool) (es : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish q r.val d es=
      (groupFeed c (init,false) (groupBitStep step) (fun z=>(finish z.1,z.2))
        r.val d (padForward u v marker c item q r es)).1 := by
  induction es generalizing q r d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      exact congrArg (List.cons (LevelEvent.leaf (α:=B×Bool) x)) (ih q r d)
    | done a =>
      have cp:=fused_packet_correct c item init step finish marker a (triggerHit u v c q a) r.val d.1 d.2
      have count:=fused_countdown c init step finish marker a (triggerHit u v c q a) r d.1
      simp only [fusedRead,padForward,groupFeed_append,cp]
      rw [count,ih]

theorem fused_level (u v marker : Label) (c : ℕ) (item : I) (first : Bool)
    (init : D) (step : D→Label→D) (finish : D→B) (es : List (LevelEvent I Label)) :
    fusedRead u v marker c item init step finish (triggerStart c first) (c+1) (init,false) es =
      (runLevel u v marker c item first init step finish es).1 := by
  simpa [runLevel,pad_reset] using
    fused_read_correct u v marker c item init step finish (triggerStart c first) (padResidue c (-1)) (init,false) es

end ExactPatternStream.ImplementationProof
end

/- Stage.FlatScheduler -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch

private theorem lemma92FlatScheduler_bypass {I S R : Type} (sink : R→LevelEvent I Label→R) (fs : List (FlatStage I S))
    (item : I) (n : ℕ) (tail : List (LevelEvent I Label)) (acc : R) :
    sweepHandler.feed sink fs acc (List.replicate n (.leaf item)++tail)=
      sweepHandler.feed sink fs (repeatLeaves sink item n acc) tail := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    change sweepHandler.feed sink fs (sink acc (.leaf item)) (List.replicate n (.leaf item)++tail)=_
    exact ih _

private theorem lemma92FlatScheduler_sweep_one {I S R : Type} (sink : R→LevelEvent I Label→R) (f : FlatStage I S)
    (fs : List (FlatStage I S)) (acc : R) (e : LevelEvent I Label) :
    let z:=singleFlat f e
    let q:=sweepHandler.feed sink fs acc z.2
    sweepHandler.push sink (f::fs) acc e=(z.1::q.1,q.2) := by
  cases e with
  | leaf _ => rfl
  | done a =>
    let z:=f.update f.state a
    let up:={f with state:=z.1}
    let base:=repeatLeaves sink f.item z.2.1 acc
    let tail:=z.2.2.toList.map (fun v => LevelEvent.done (L:=I) v)
    change (up::(sweep sink fs z.2.2 base).1,(sweep sink fs z.2.2 base).2)=
      (up::(sweepHandler.feed sink fs acc (List.replicate z.2.1 (.leaf f.item)++tail)).1,
        (sweepHandler.feed sink fs acc (List.replicate z.2.1 (.leaf f.item)++tail)).2)
    rw [lemma92FlatScheduler_bypass]
    dsimp only [base,tail]
    cases h : z.2.2 with
    | none => cases fs <;> rfl
    | some v => rfl

private theorem lemma92FlatScheduler_sweep_batch {I S R : Type} (sink : R→LevelEvent I Label→R)
    (f : FlatStage I S) (fs : List (FlatStage I S)) (acc : R) (es : List (LevelEvent I Label)) :
    let z:=events singleFlat f es
    let q:=sweepHandler.feed sink fs acc z.2
    sweepHandler.feed sink (f::fs) acc es=(z.1::q.1,q.2) := by
  induction es generalizing f fs acc with
  | nil => rfl
  | cons x xs ih =>
    have step:=lemma92FlatScheduler_sweep_one sink f fs acc x
    dsimp only at step
    simp only [Handler.feed,List.foldl_cons,step,events,List.foldl_append]
    apply ih

theorem sweep_correct {I S R : Type} (sink : R→LevelEvent I Label→R)
    (stages : List (FlatStage I S)) (acc : R) (es : List (LevelEvent I Label)) :
    (sweepHandler.feed sink stages acc es).2=(flatSequence stages es).foldl sink acc := by
  induction stages generalizing acc es with
  | nil =>
    induction es generalizing acc with
    | nil => rfl
    | cons e es ih => cases e <;> exact ih _
  | cons f fs ih =>
    rw [lemma92FlatScheduler_sweep_batch]; exact ih _ _

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPacket -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

theorem packet_sweep {I S R : Type} (sink : R→LevelEvent I Label→R)
    (fs : List (FlatStage I S)) (carry : Option Label) (r : R) :
    let q:=packetSweep fs carry
    sweep sink fs carry r=(q.1,q.2.trace.foldl sink r) := by
  have repeated (i : I) (n : ℕ) (x : R) :
      repeatLeaves sink i n x=(List.replicate n (LevelEvent.leaf i)).foldl sink x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simpa only [repeatLeaves,List.replicate_succ,List.foldl_cons] using ih (sink x (.leaf i))
  induction fs generalizing carry r with
  | nil => cases carry <;> rfl
  | cons f fs ih =>
    cases carry with
    | none => rfl
    | some a =>
      let z:=f.update f.state a
      let up:=packetSweep fs z.2.2
      change ({f with state:=z.1}::(sweep sink fs z.2.2 _).1,(sweep sink fs z.2.2 _).2)=_
      rw [ih,repeated]
      simp [packetSweep,TopPacket.trace,z,List.foldl_append]

end ExactPatternStream.ImplementationProof
end

/- Stage.ReachableCodes -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem expand_coded (σ m i w : ℕ) (S : List ParseTree) (ρ : ℕ→ℕ) (h : ∀ z∈S,Coded σ m i z.label) :
    ∀ z∈expand S ρ (.padding i w),Coded σ m i z.label := by
  intro z hz
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz
  split
  · rename_i a he
    have ha:=List.mem_of_find?_eq_some he; simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using h _ (List.getElem_mem ha)
  · exact .marker i

private theorem lemma92ReachableCodes_parents_coded {σ m : ℕ} (ω : Seeds σ m) (i w c : ℕ) (u v : Label) (S : List ParseTree)
    (A : List Bool) (h : ∀ z∈S,Coded σ m i z.label) (d : ℕ)
    (sized : ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,
      WeightProof.Accurate σ m d z ∧ wt z.leaves≤2^bigL σ m) :
    ∀ z∈(padGroup (seededF ω) i w u c v S A).2.2.2.2.1,Coded σ m (i+1) z.label := by
  let H:=paddedNodes S A i w u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  intro z hz
  obtain ⟨acc,small⟩:=sized z hz
  change z∈(List.range (Z.length/g)).map (fun j => parentNode (seededF ω) i u v c (slice Z (j*g) ((j+1)*g))) at hz
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
  have span : (j+1)*g≤ Z.length := (Nat.mul_le_mul_right g (List.mem_range.mp hj)).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  let X:=G.map (fun a => a.2.label)
  have len : X.length=g := by simp [X,G,slice,Nat.add_mul] at span ⊢; omega
  have legal : ∀ l∈X,Coded σ m i l := by
    intro l hl; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
    have ha' : a∈Z:=List.mem_of_mem_drop (List.mem_of_mem_take ha)
    exact expand_coded σ m i w S _ h _ (List.of_mem_zip ha').2
  have keylen : (keyOf σ m i X).length=g*levelBits σ m i := (key_width X legal).trans (by rw [len])
  let z:=sumK (kCnt σ m) (X.map (cntOf σ m))
  have hlower : val z≤ wt (parentNode (seededF ω) i u v c G).leaves := by exact_mod_cast acc.2.1
  have hf:=counter_fields (show IsCounter (kCnt σ m) z from acc.1) (hlower.trans small)
  exact Coded.node (HashProof.hash_width _ _ _ _ keylen) hf.1 hf.2

set_option maxHeartbeats 600000 in
theorem levels_coded {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤ P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    (∀ z∈L.P,Coded σ P.length j z.label) ∧ ∀ z∈L.T,Coded σ P.length j z.label := by
  let m:=P.length
  let B:=seededBuild P T ω
  have hs : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have hc : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by dsimp [m]; omega)
  have hk : 1≤ kCnt σ m := Nat.clog_pos (by decide) (by dsimp [bigL]; omega)
  have hB : B≠[] := by apply buildFrom_ne_nil
  have hlast : topIndex B< B.length := by have:=List.length_pos_iff.mpr hB; unfold topIndex; omega
  obtain ⟨hp,ht⟩:=WeightProof.initial_ok σ m (rawStr P) (rawStr T)
  have ha:=WeightProof.levels_accurate ω hk ((rawStr P).length+2) 0 1 0 _ (false :: List.replicate ((rawStr P).length+1) true)
    _ (List.replicate ((rawStr T).length+1) true) [] [] [] [] hp ht
  have accur (r : ℕ) (hr : r≤ topIndex B) :=
    ha r (hr.trans_lt hlast)
  have start (S : List (Fin σ)) : ∀ z∈(rawStr S).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
    intro z hz; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp ha; exact .raw b.isLt
  induction j with
  | zero =>
    have hP : ∀ z∈ParseTree.base .guard false :: (rawStr P).map (fun a => ParseTree.base (.sym a) true),Coded σ m 0 z.label := by
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact .guard
      · exact start P _ hz
    unfold seededBuild build; rw [buildFrom]; dsimp only; split_ifs <;> exact ⟨hP,start T⟩
  | succ j ih =>
    let L:=lvl B j
    let D:=lvl B (j+1)
    have adj:=adjacent (seededF ω) (rawStr P) (rawStr T) j (show j< topIndex B from hj)
    have ind : L.i=j := (dimensions (seededF ω) (rawStr P) (rawStr T) j (Nat.le_of_lt hj)).1
    obtain ⟨pc,tc⟩:=ih (Nat.le_of_lt hj)
    have shape:=reachable_shape (seededF ω) (rawStr P) (rawStr T) (j+1) hj
    have width:=level_width_bound P T ω hm (j+1) hj
    have small (z : ParseTree) (hz : z.leaves.length=D.w) : wt z.leaves≤2^bigL σ m :=
      (List.length_filter_le _ _).trans (hz.le.trans width)
    have raw:=accur (j+1) hj
    change Adjacent (seededF ω) L D at adj
    change (∀ z∈L.P,Coded σ m j z.label) at pc
    change (∀ z∈L.T,Coded σ m j z.label) at tc
    have pnext:=adj.next.pat
    have tnext:=adj.next.txt
    change D.P=_ at pnext; change D.T=_ at tnext
    change (∀ z∈D.P,Coded σ m (j+1) z.label) ∧ ∀ z∈D.T,Coded σ m (j+1) z.label
    rw [←ind] at pc tc ⊢
    constructor
    · rw [pnext]; apply lemma92ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.P L.AP pc (0+WeightProof.cost B (j+1))
      intro z hz; rw [←pnext] at hz; exact ⟨raw.1 z hz,small z (shape.1.width z hz)⟩
    · rw [tnext]; apply lemma92ReachableCodes_parents_coded ω L.i L.w L.c L.u L.v L.T L.AT tc (0+WeightProof.cost B (j+1))
      intro z hz; rw [←tnext] at hz; exact ⟨raw.2 z hz,small z (shape.2.width z hz)⟩

end ExactPatternStream.SoundProof
end

/- Stage.TrainedNodeWidth -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof

theorem trained_width_product {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    let B := seededBuild P T ω
    (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g := by
  let B := seededBuild P T ω
  change i≤ topIndex B at hi
  change (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g
  induction i with
  | zero =>
    change (lvl (build (seededF ω) (rawStr P) (rawStr T)) 0).w=_
    unfold build; rw [buildFrom]; dsimp only
    split_ifs <;> simp [lvl,lastLevel]
  | succ i ih =>
    have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i (by omega : i< topIndex B)
    have next : (lvl B (i+1)).w=(lvl B i).w*(lvl B i).g := (parent_facts _ _ _ adj).width
    rw [Finset.prod_range_succ,next,ih (by omega)]

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingBank -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem bank_cut {S : Type} (fs : PatternBank S) (x : ℕ) (tail : TrainingEvents) :
    let packet:=packetSweep fs (some (.raw x))
    flatSequence fs (.leaf (.one (.sym x)) :: .done (.raw x) :: tail)=
      .leaf (.one (.sym x)) :: (packet.2.trace++flatSequence packet.1 tail) := by
  let append:=fun (s : TrainingEvents) (e : LevelEvent LeafItem Label)=> s++[e]
  have collect (es ys : TrainingEvents) : es.foldl append ys=ys++es := by
    induction es generalizing ys with
    | nil => simp
    | cons e es ih => simp [append,ih,List.append_assoc]
  have full:=sweep_correct append fs [] (.leaf (.one (.sym x)) :: .done (.raw x) :: tail)
  change (sweepHandler.feed append (sweep append fs (some (.raw x)) _).1
    (sweep append fs (some (.raw x)) _).2 tail).2=_ at full
  rw [packet_sweep,sweep_correct,collect,collect,collect] at full
  simpa [sweepHandler,append,List.append_assoc] using full.symm

end ExactPatternStream.ImplementationProof
end

/- Stage.ExpandWindows -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem pad_as_expand {A : Type*} [DecidableEq A] (S : List A) (C : List Bool) (u v z : A)
    (c : ℕ) (hne : u≠v) (hz : z∉S) :
    (pad S C u c v z).1=expand S (padRho S C u c v) z := by
  let r:=padRho S C u c v
  let W:=(pad S C u c v z).1
  let H:=expand S r z
  have lh : H.length=r S.length := by simp [H,expand]
  change W=H
  apply List.ext_getElem ((pad_sizes S C u v z c hne).1.trans lh.symm)
  intro j hj hk
  change j< W.length at hj
  suffices W.getD j z=H.getD j z by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] using this
  by_cases hit : ∃ k< S.length,r k=j
  · obtain ⟨k,hi,rfl⟩:=hit
    exact (copied_symbol S C u v z c k hne hi).trans (expand_eq S r z (rho_strict ..) hi).symm
  have he:=expand_other S r z j (fun k hk e => hit ⟨k,hk,e⟩)
  apply Eq.trans _ he.symm
  by_contra! h
  exact hit (pad_support S C u v z c hne hz j h)

theorem erase_before {A : Type*} [DecidableEq A] (S : List A) (r : ℕ→ℕ) (z : A) (q : ℕ)
    (hr : StrictMono r) (h0 : r 0=0) (hz : z∉S) (hq : q≤ S.length) :
    erase ((expand S r z).take (r q)) z=S.take q := by
  induction q with
  | zero => simp [h0,erase]
  | succ q ih =>
    have hlt : q< S.length := hq
    have he:=position_split S r hr z q hlt
    rw [prefix_split _ (r q) (r (q+1)) (hr.monotone (by omega)),he,List.take_succ_eq_append_getElem hlt]
    have hh:=ih hlt.le
    have hne : S[q]≠z := by intro e; exact hz (e ▸ List.getElem_mem hlt)
    simpa [erase,List.filter_append,List.filter_cons,List.filter_replicate,hne] using congrArg (· ++ [S[q]]) hh

end ExactPatternStream.SoundProof
end

/- Stage.OnlineTraceExpand -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof ExactPatternStream.SoundProof

variable {L α β : Type*}

private theorem lemma92OnlineTraceExpand_markers_unmark (item : L) (marker : Label) (n : ℕ) :
    (markerNodes item marker n).map unmark=List.replicate n ([item],marker) := by
  induction n <;> simp [markerNodes,unmark,List.replicate_succ, *]

private theorem lemma92OnlineTraceExpand_packet_unmark (item : L) (marker : Label) (n : TraceNode L Label) (hit : Bool) (k : ℕ) :
    (packetNodes item marker n hit k).map unmark =
      n :: List.replicate (if hit then k else 0) ([item],marker) := by
  cases hit <;> simp [packetNodes,unmark,lemma92OnlineTraceExpand_markers_unmark]

private theorem lemma92OnlineTraceExpand_stream_erasure (u v marker : Label) (c : ℕ) (item : L)
    (q : TriggerState c) (r : Fin (c+2)) (xs : List (TraceNode L Label))
    (fresh : marker∉xs.map Prod.snd) :
    let p := (paddedTraceNodes u v marker c item q r xs).map unmark
    p.filter (fun z=> z.2!=marker)=xs ∧ ∀ z∈p, z.2=marker → z=([item],marker) := by
  induction xs generalizing q r with
  | nil => simp [paddedTraceNodes]
  | cons x xs ih =>
    have ha : x.2≠marker := by intro h; exact fresh (by simp [h])
    have hx : marker∉xs.map Prod.snd := by simpa [Ne.symm ha] using fresh
    obtain ⟨he,hm⟩ := ih (triggerRead u c q x.2)
      (padEmit c marker x.2 (triggerHit u v c q x.2) r).2 hx
    simp only [paddedTraceNodes,List.map_append,lemma92OnlineTraceExpand_packet_unmark,List.cons_append]
    constructor
    · simp [List.filter_append,List.filter_replicate,ha,he]
    · intro z hz eqn
      rcases List.mem_cons.mp hz with h|h
      · exact False.elim (ha (h ▸ eqn))
      · rcases List.mem_append.mp h with h|h
        · exact (List.mem_replicate.mp h).2
        · exact hm z h eqn

private theorem lemma92OnlineTraceExpand_mask_unique (p : α → Bool) (z : α) (xs ys : List α)
    (mask : xs.map p=ys.map p) (non : xs.filter (fun x=> !p x)=ys.filter (fun x=> !p x))
    (xm : ∀ x∈xs,p x=true → x=z) (ym : ∀ y∈ys,p y=true → y=z) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using mask.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at mask
    | cons y ys =>
      obtain ⟨bits,rest⟩:=List.cons.inj mask
      have xx := xm x (.head _)
      have yy := ym y (.head _)
      cases h : p x with
      | true =>
        have k : p y=true := bits ▸ h
        simp [h,k] at non
        exact congrArg₂ List.cons ((xx h).trans (yy k).symm)
          (ih ys rest non (fun a ha=> xm a (.tail _ ha)) (fun a ha=> ym a (.tail _ ha)))
      | false =>
        have k : p y=false := bits ▸ h
        simp [h,k] at non
        exact congrArg₂ List.cons non.1 (ih ys rest non.2
          (fun a ha=> xm a (.tail _ ha)) (fun a ha=> ym a (.tail _ ha)))

theorem map_expand (f : α → β) (S : List α) (ρ : ℕ → ℕ) (z : α) :
    (expand S ρ z).map f=expand (S.map f) ρ (f z) := by
  simp only [expand,List.map_map,List.length_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  cases h : (List.range S.length).find? (fun j => ρ j == i) with
  | none => rfl
  | some j => simp [List.getD_eq_getElem?_getD]

private theorem lemma92OnlineTraceExpand_mem_expand (S : List α) (ρ : ℕ → ℕ) (z x : α) (h : x∈expand S ρ z) :
    x=z ∨ x∈S := by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
  cases e : (List.range S.length).find? (fun j=> ρ j==i) with
  | none => simp [e]
  | some j =>
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some e)
    simp [e,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hmem]

theorem paddedTraceNodes_expand (u v marker : Label) (c : ℕ) (item : L)
    (nodes : List (TraceNode L Label)) (A : List Bool) (hne : u≠v) (fresh : marker∉nodes.map Prod.snd)
    (follows : ∀ j, 1≤ j → j≤ nodes.length →
      A.getD j false=alphaOf ((nodes.map Prod.snd).getD (j-1) default)) :
    let S:=nodes.map Prod.snd
    let q:=triggerStart c (A.getD 0 false)
    let r:=padResidue c (-1)
    (paddedTraceNodes u v marker c item q r nodes).map unmark =
      expand nodes (padRho S A u c v) ([item],marker) := by
  classical
  let S := nodes.map Prod.snd
  let z : TraceNode L Label := ([item],marker)
  let ρ := padRho S A u c v
  let q := triggerStart c (A.getD 0 false)
  let r := padResidue c (-1)
  let ns := paddedTraceNodes u v marker c item q r nodes
  let xs := ns.map unmark
  let ys := expand nodes ρ z
  have shape : xs.map Prod.snd = (pad S A u c v marker).1 := by
    have hc := padForward_completions u v marker c item q r (levelTrace nodes [])
    rw [padTrace_exact,trace_completions,trace_completions] at hc
    have hp := readPadded_of_following S A u v marker c hne (by simpa [S] using follows)
    have hw := congrArg Prod.fst hp
    rw [←hc] at hw
    simpa [xs,ns,unmark,List.map_map,Function.comp_def] using hw
  have shape' : ys.map Prod.snd = (pad S A u c v marker).1 := by
    exact (map_expand Prod.snd nodes ρ z).trans (pad_as_expand S A u v marker c hne fresh).symm
  have er := lemma92OnlineTraceExpand_stream_erasure u v marker c item q r nodes fresh
  have em : ∀ x∈ys,x.2=marker → x=z := by
    intro x hx eqn
    rcases lemma92OnlineTraceExpand_mem_expand nodes ρ z x hx with h|h
    · exact h
    · exact False.elim (fresh (List.mem_map.mpr ⟨x,h,eqn⟩))
  have nz : z∉nodes := by intro hz; exact fresh (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have h0 : ρ 0=0 := by
    dsimp [ρ,padRho]; cases trigOcc S A u c v <;> simp [padShift]
  have eraseY := erase_before nodes ρ z nodes.length (rho_strict ..) h0 nz le_rfl
  have rawY : erase ys z=nodes := by
    have len : (expand nodes ρ z).length≤ ρ nodes.length := by simp [expand]
    simpa only [List.take_of_length_le len,List.take_length] using eraseY
  have filt : ys.filter (fun x=> x.2!=marker)=nodes := by
    rw [←rawY]; unfold erase
    apply List.filter_congr
    intro a h
    have iff : a.2=marker ↔ a=z := ⟨em a h,fun he=> he ▸ rfl⟩
    by_cases e : a.2=marker
    · simp [iff.mp e,z]
    · simp [e, (iff.not.mp e)]
  apply lemma92OnlineTraceExpand_mask_unique (fun x : TraceNode L Label=> decide (x.2=marker)) z xs ys
  · have h:=congrArg (List.map (fun lab=> decide (lab=marker))) (shape.trans shape'.symm)
    simpa [List.map_map,Function.comp_def] using h
  · have b (a : TraceNode L Label) : (!decide (a.2=marker))=(a.2!=marker) := by
      by_cases e : a.2=marker <;> simp [e]
    simpa only [b] using er.1.trans filt.symm
  · intro a h ht; exact er.2 a h (of_decide_eq_true ht)
  · intro a h ht; exact em a h (of_decide_eq_true ht)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineLevelTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {L δ β : Type*}

theorem runLevel_trace (u v marker : Label) (c : ℕ) (item : L) (A : List Bool)
    (init : δ) (step : δ → Label → δ) (finish : δ → β)
    (nodes : List (TraceNode L Label)) (trailing : List L)
    (hne : u≠v) (fresh : marker∉nodes.map Prod.snd)
    (follows : ∀ j, 1≤ j → j≤ nodes.length →
      A.getD j false=alphaOf ((nodes.map Prod.snd).getD (j-1) default)) :
    let S:=nodes.map Prod.snd
    let X:=expand nodes (padRho S A u c v) ([item],marker)
    let g:=c+2
    let R:=slice X ((X.length/g)*g) X.length
    let out:=(runLevel u v marker c item (A.getD 0 false) init step finish (levelTrace nodes trailing)).1
    out=levelTrace ((chunks (fun block=> block.flatMap Prod.fst) X g).zip
      (out.filterMap LevelEvent.done?)) (R.flatMap Prod.fst++trailing) := by
  let S:=nodes.map Prod.snd
  let X:=expand nodes (padRho S A u c v) ([item],marker)
  let g:=c+2
  let ns:=paddedTraceNodes u v marker c item (triggerStart c (A.getD 0 false)) (padResidue c (-1)) nodes
  let fin:=fun d : δ×Bool=>(finish d.1,d.2)
  let ps:=chunks (groupedNode (init,false) (groupBitStep step) fin) ns g
  let rem:=slice ns ((ns.length/g)*g) ns.length
  have raw : ns.map unmark=X := paddedTraceNodes_expand u v marker c item nodes A hne fresh follows
  have lens : X.length=ns.length := by rw [←raw,List.length_map]
  have slice_raw (i j : ℕ) : slice X i j=(slice ns i j).map unmark := by rw [←raw]; simp [slice]
  have leaves (xs : List (TraceNode L (Label×Bool))) :
      (xs.map unmark).flatMap Prod.fst=xs.flatMap Prod.fst := by
    simp [unmark,List.flatMap_map,Function.comp_def]
  have shape : ps.map Prod.fst=chunks (fun X=> X.flatMap Prod.fst) X g := by
    simp [ps,chunks,groupedNode,List.map_map,Function.comp_def,lens,slice_raw,leaves]
  have tail : (slice X ((X.length/g)*g) X.length).flatMap Prod.fst = rem.flatMap Prod.fst := by
    rw [lens,slice_raw,leaves]
  have h:=groupTrace_exact c (init,false) (groupBitStep step) fin ns trailing
  have stream : (runLevel u v marker c item (A.getD 0 false) init step finish (levelTrace nodes trailing)).1 =
      levelTrace ps (rem.flatMap Prod.fst++trailing) := by
    unfold runLevel
    rw [padTrace_exact]
    exact h
  dsimp only
  change _=levelTrace ((chunks _ X g).zip _) ((slice X _ _).flatMap Prod.fst++_)
  rw [stream,trace_completions,tail]
  exact congrArg (fun ns => levelTrace ns (rem.flatMap Prod.fst++trailing)) (List.zip_of_prod shape rfl)

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineBuildLevel -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof ExactPatternStream.SoundProof

theorem labels_padGroup (F : GroupHash) (S : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (hne : u≠v) (fresh : Label.marker i∉labels S) :
    let p := pad (labels S) A u c v (.marker i)
    let G := padGroup F i w u c v S A
    group p.1 p.2 c (parentLabel F i u v c) =
      (labels G.2.2.2.2.1,G.2.2.2.2.2.1,labels G.2.2.2.2.2.2) := by
  let Z := payload S A i w u c v
  let W := (pad (labels S) A u c v (.marker i)).1
  let B := (pad (labels S) A u c v (.marker i)).2
  let g := c+2
  have zw : Z.map (fun p => p.2.label)=W := by
    have hp := (payload_spec S A i w u c v hne).2.2
    have pl := padded_labels S A u v c i w hne fresh
    calc
      _ = labels (Z.map Prod.snd) := by simp [labels,List.map_map,Function.comp_def]
      _ = W := by rw [show Z.map Prod.snd = paddedNodes S A i w u c v from hp]; exact pl
  have len : W.length=Z.length := by rw [←zw,List.length_map]
  have sl (x y : ℕ) : slice W x y=(slice Z x y).map (fun p=> p.2.label) := by
    rw [←zw]; simp [slice]
  change ((List.range (W.length/g)).map (fun j=> parentLabel F i u v c (slice W (j*g) ((j+1)*g))),
    (List.range (W.length/g+1)).map (fun j=> B.getD (j*g) false),
    slice W ((W.length/g)*g) W.length) = _
  change _ = (labels ((List.range (Z.length/g)).map
    (fun j=> parentNode F i u v c (slice Z (j*g) ((j+1)*g)))),
    (List.range (Z.length/g+1)).map (fun j=> B.getD (j*g) false),
    labels ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd))
  rw [len]
  simp only [labels,List.map_map,Function.comp_def,sl,parentNode,parentLabel,ParseTree.label]

private theorem lemma92OnlineBuildLevel_group_congr_full {α β : Type*} (S : List α) (A : List Bool) (c : ℕ)
    (f k : List α → β) (eqn : ∀ X∈chunks id S (c+2), f X=k X) :
    group S A c f=group S A c k := by
  apply Prod.ext
  · change (List.range _).map _=(List.range _).map _
    apply List.map_congr_left
    intro j hj
    exact eqn _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  · rfl

theorem runLevel_eq_padGroup {L δ : Type*} (F : GroupHash) (S : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (item : L) (init : δ) (step : δ → Label → δ)
    (finish : δ → Label) (es : List (LevelEvent L Label))
    (hne : u≠v) (fresh : Label.marker i∉labels S) (completions : es.filterMap LevelEvent.done?=labels S)
    (follows : ∀ j, 1≤ j → j≤(labels S).length →
      A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (correct : ∀ X ∈ chunks id (pad (labels S) A u c v (.marker i)).1 (c+2),
      finish (X.foldl step init)=parentLabel F i u v c X) :
    let G := padGroup F i w u c v S A
    let e := runLevel u v (.marker i) c item (A.getD 0 false) init step finish es
    let done := e.1.filterMap LevelEvent.done?
    done.map Prod.fst=labels G.2.2.2.2.1 ∧ false::done.map Prod.snd=G.2.2.2.2.2.1 ∧
      e.2.2.1=(labels G.2.2.2.2.2.2).foldl step init := by
  have h := runLevel_exact u v (.marker i) c item init step finish es A hne
    (by simpa only [completions] using follows)
  dsimp only at h ⊢
  rw [completions,lemma92OnlineBuildLevel_group_congr_full _ _ _ _ _ correct,labels_padGroup F S A u v c i w hne fresh] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineTreeTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof

variable {L α β δ : Type*}

theorem map_levelTrace (f : α→β) (ns : List (TraceNode L α)) (xs : List L) :
    (levelTrace ns xs).map (LevelEvent.mapDone f)=
      levelTrace (ns.map (fun n=>(n.1,f n.2))) xs := by
  have leaves (ys : List L) :
      (ys.map LevelEvent.leaf).map (LevelEvent.mapDone f)=ys.map LevelEvent.leaf := by
    simp [List.map_map,Function.comp_def,LevelEvent.mapDone]
  induction ns with
  | nil => simp [levelTrace,leaves]
  | cons n ns ih =>
    have eqv (a : TraceNode L α) (rs : List (TraceNode L α)) :
        levelTrace (a::rs) xs=nodeEvents a++levelTrace rs xs := by
      simp [levelTrace,List.append_assoc]
    have eqv' (a : TraceNode L β) (rs : List (TraceNode L β)) :
        levelTrace (a::rs) xs=nodeEvents a++levelTrace rs xs := by
      simp [levelTrace,List.append_assoc]
    rw [eqv,List.map_cons,eqv',List.map_append,ih]
    simp [nodeEvents,leaves,LevelEvent.mapDone]

private theorem lemma92OnlineTreeTrace_zip_map_right (f : α→β) (xs : List L) (ys : List α) :
    (xs.zip ys).map (fun n=>(n.1,f n.2))=xs.zip (ys.map f) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys <;> simp [ih]

theorem runLevel_treeTrace (F : GroupHash) (items : ParseTree→List L)
    (S stack : List ParseTree) (A : List Bool) (u v : Label) (c i w : ℕ) (item : L)
    (init : δ) (step : δ → Label → δ) (finish : δ → Label)
    (hne : u≠v) (fresh : Label.marker i∉labels S)
    (follows : ∀ j, 1≤ j → j≤(labels S).length →
      A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (correct : ∀ X ∈ chunks id (pad (labels S) A u c v (.marker i)).1 (c+2),
      finish (X.foldl step init)=parentLabel F i u v c X)
    (padItem : items (.padding i w)=[item])
    (parentItems : ∀ cs,items (parentNode F i u v c cs)=cs.flatMap (fun p=> items p.2)) :
    let G:=padGroup F i w u c v S A
    let input:=levelTrace (S.map (frameOf items)) (stack.flatMap items)
    let out:=(runLevel u v (.marker i) c item (A.getD 0 false) init step finish input).1
    out.map (LevelEvent.mapDone Prod.fst) =
      levelTrace (G.2.2.2.2.1.map (frameOf items)) ((G.2.2.2.2.2.2++stack).flatMap items) := by
  let ns:=S.map (frameOf items)
  let trailing:=stack.flatMap items
  let Z:=payload S A i w u c v
  let G:=padGroup F i w u c v S A
  let ρ:=padRho (labels S) A u c v
  let X:=expand ns ρ ([item],Label.marker i)
  let g:=c+2
  let R:=slice X ((X.length/g)*g) X.length
  let out:=(runLevel u v (.marker i) c item (A.getD 0 false) init step finish (levelTrace ns trailing)).1
  have labs : ns.map Prod.snd=labels S := by simp [ns,frameOf,labels,List.map_map,Function.comp_def]
  have hz : Z.map Prod.snd=paddedNodes S A i w u c v := (payload_spec S A i w u c v hne).2.2
  have eX : X=Z.map (fun p=> frameOf items p.2) := by
    have e:=map_expand (frameOf items) S ρ (.padding i w)
    have ep : frameOf items (.padding i w)=([item],Label.marker i) := by simp [frameOf,padItem,ParseTree.label]
    rw [ep] at e
    calc
      X = (paddedNodes S A i w u c v).map (frameOf items) := e.symm
      _ = _ := by rw [←hz]; simp [List.map_map,Function.comp_def]
  have eLen : X.length=Z.length := by rw [eX,List.length_map]
  have eSlice (a b : ℕ) : slice X a b=(slice Z a b).map (fun p=> frameOf items p.2) := by
    rw [eX]; simp [slice]
  have ps : chunks (fun block=> block.flatMap Prod.fst) X g=G.2.2.2.2.1.map items := by
    change _=(chunks (parentNode F i u v c) Z g).map items
    simp [chunks,eLen,eSlice,frameOf,parentItems,List.map_map,List.flatMap_map,Function.comp_def]
  have rem : R.flatMap Prod.fst=G.2.2.2.2.2.2.flatMap items := by
    change (slice X _ X.length).flatMap Prod.fst = ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd).flatMap items
    rw [eLen,eSlice]; simp [frameOf,List.flatMap_map,Function.comp_def]
  have ordered := runLevel_trace u v (.marker i) c item A init step finish ns trailing hne
    (labs ▸ fresh) (by simpa [labs,ns,frameOf,labels,List.map_map,Function.comp_def] using follows)
  dsimp only at ordered
  rw [labs] at ordered
  change out=levelTrace ((chunks _ X g).zip (out.filterMap LevelEvent.done?)) (R.flatMap Prod.fst++trailing) at ordered
  have ds := runLevel_eq_padGroup F S A u v c i w item init step finish (levelTrace ns trailing)
    hne fresh (by rw [trace_completions,labs]) follows correct
  have ed : (out.filterMap LevelEvent.done?).map Prod.fst=labels G.2.2.2.2.1 := ds.1
  have zz : G.2.2.2.2.1.map (frameOf items) = (G.2.2.2.2.1.map items).zip (labels G.2.2.2.2.1) :=
    List.zip_of_prod (by simp [frameOf,List.map_map,Function.comp_def])
      (by simp [frameOf,labels,List.map_map,Function.comp_def])
  change out.map _=levelTrace _ _
  calc
    _ = (levelTrace ((chunks _ X g).zip (out.filterMap LevelEvent.done?))
      (R.flatMap Prod.fst++trailing)).map (LevelEvent.mapDone Prod.fst) := congrArg _ ordered
    _ = _ := by rw [map_levelTrace,lemma92OnlineTreeTrace_zip_map_right,ed,ps,rem,←zz]; simp [trailing,G]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineItemTrace -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream.CompletenessProof ExactPatternStream.OnlineReport

private theorem lemma92OnlineItemTrace_childItems_flat (cs : List (Bool×ParseTree)) :
    childItems cs=cs.flatMap (fun p=> nodeItems p.2) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => cases x; simp [childItems,ih]

theorem runLevel_itemTrace {δ : Type*} (F : GroupHash) (S stack : List ParseTree) (A : List Bool)
    (u v : Label) (c i w : ℕ) (init : δ) (step : δ → Label → δ) (finish : δ → Label)
    (hne : u≠v) (fresh : Label.marker i∉labels S)
    (follows : ∀ j, 1≤ j → j≤(labels S).length →
      A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (correct : ∀ X ∈ chunks id (pad (labels S) A u c v (.marker i)).1 (c+2),
      finish (X.foldl step init)=parentLabel F i u v c X) :
    let G:=padGroup F i w u c v S A
    let input:=levelTrace (S.map (fun t=>(nodeItems t,t.label))) (stack.flatMap nodeItems)
    let out:=(runLevel u v (.marker i) c (.padding w) (A.getD 0 false) init step finish input).1
    out.map (LevelEvent.mapDone Prod.fst) =
      levelTrace (G.2.2.2.2.1.map (fun t=>(nodeItems t,t.label))) ((G.2.2.2.2.2.2++stack).flatMap nodeItems) := by
  apply runLevel_treeTrace F nodeItems S stack A u v c i w (.padding w) init step finish hne fresh follows correct
  · rfl
  · intro cs
    exact lemma92OnlineItemTrace_childItems_flat cs

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineChunkDomain -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

theorem padded_chunk_source {σ m : ℕ} (S : List ParseTree) (A : List Bool) (u v : Label)
    (c i w : ℕ) (hne : u≠v) (fresh : Label.marker i∉labels S)
    (coded : ∀ t∈S,Coded σ m i t.label) (X : List Label)
    (mem : X∈chunks id (pad (labels S) A u c v (.marker i)).1 (c+2)) :
    let g:=c+2
    let Z:=payload S A i w u c v
    X.length=g ∧ (∀ x∈X, Coded σ m i x) ∧
      ∃ q : ℕ, X=(slice Z (q*g) ((q+1)*g)).map (fun a=> a.2.label) := by
  let Z:=payload S A i w u c v
  let H:=paddedNodes S A i w u c v
  let W:=(pad (labels S) A u c v (.marker i)).1
  let g:=c+2
  have ph : labels H=W := padded_labels S A u v c i w hne fresh
  have zh : Z.map Prod.snd=H := (payload_spec S A i w u c v hne).2.2
  have zw : Z.map (fun a=> a.2.label)=W := by
    rw [←ph,←zh]
    simp [labels,List.map_map,Function.comp_def]
  change X∈(List.range (W.length/g)).map (fun q=> id (slice W (q*g) ((q+1)*g))) at mem
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp mem
  have span : (q+1)*g≤ W.length := (Nat.mul_le_mul_right g (List.mem_range.mp hq)).trans (Nat.div_mul_le_self _ _)
  change (slice W (q*g) ((q+1)*g)).length=g ∧ (∀ x∈slice W (q*g) ((q+1)*g), Coded σ m i x) ∧ _
  refine ⟨?_,?_,q,?_⟩
  · simp [slice,Nat.succ_mul] at span ⊢; omega
  · intro x hx
    have hw : x∈W := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    rw [←ph] at hw
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hw
    exact expand_coded σ m i w S _ coded t ht
  · change slice W (q*g) ((q+1)*g)=_
    simp [←zw,slice,Z,g]

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineParentCorrect -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

theorem canonical_chunks {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j< topIndex (seededBuild P T ω)) :
    let L:=lvl (seededBuild P T ω) j
    let keyLen:=L.g*levelBits σ P.length L.i
    let ev:=canonicalParent σ P.length L.i L.c T.length L.u L.v
    ∀ (S : List ParseTree) (A : List Bool), ((S=L.P ∧ A=L.AP) ∨ (S=L.T ∧ A=L.AT)) →
      ∀ X ∈ chunks id (pad (labels S) A L.u L.c L.v (.marker L.i)).1 L.g,
        ev.run (levelSeed ω L.i keyLen) X=seededF ω L.i L.u L.v L.c X := by
  let L:=lvl (seededBuild P T ω) j
  have computes:=(Classical.choose_spec (GroupReader.parent_evaluator (σ:=σ) (m:=P.length)
    L.i L.c T.length L.u L.v)).2
  dsimp only
  have idx : L.i=j := (dimensions (seededF ω) (rawStr P) (rawStr T) j hj.le).1
  have coded := levels_coded P T ω hm j hj.le
  change (∀ t∈L.P,Coded σ P.length j t.label) ∧ (∀ t∈L.T,Coded σ P.length j t.label) at coded
  rw [←idx] at coded
  have sh : BothShapes L := reachable_shape (seededF ω) (rawStr P) (rawStr T) j hj.le
  have hne : L.u≠L.v := (adjacent (seededF ω) (rawStr P) (rawStr T) j hj).distinct
  intro S A side X mem
  have valid : Label.marker L.i∉labels S ∧ (∀ t∈S, Coded σ P.length L.i t.label) := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨sh.1.noMarkers _,coded.1⟩
    · exact ⟨sh.2.noMarkers _,coded.2⟩
  obtain ⟨hl,hc,q,xq⟩:=padded_chunk_source S A L.u L.v L.c L.i L.w hne valid.1 valid.2 X mem
  have dom := reachable_payload_domain P T ω hm hmn hn j hj q S A side
  have cnts : X.map (cntOf σ P.length)=payloadCounterInputs σ P.length L S A q := by
    rw [xq]
    simp [payloadCounterInputs,List.map_map,Function.comp_def]
  have allc : ∀ a∈X,IsCounter (kCnt σ P.length) (cntOf σ P.length a) := by
    intro a ha
    apply dom.1
    change cntOf σ P.length a∈payloadCounterInputs σ P.length L S A q
    rw [←cnts]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have cap : ((X.map (cntOf σ P.length)).map val).sum≤ T.length := by rw [cnts]; exact dom.2
  exact computes ω X hl hc allc cap

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPass -/
section
namespace ExactPatternStream.ImplementationProof

private theorem lemma92PatternPass_from_view (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T U : List ParseTree) (AT AU : List Bool)
    (RP RT RU stackP stackT stackU : List ParseTree) :
    (buildFrom F fuel i w P AP T AT RP RT stackP stackT).map patternView =
      (buildFrom F fuel i w P AP U AU RP RU stackP stackU).map patternView := by
  induction fuel generalizing i w P AP T U AT AU RP RT RU stackP stackT stackU with
  | zero => rfl
  | succ fuel ih =>
    simp only [buildFrom]
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    simp only [List.map_cons,List.cons.injEq]
    exact ⟨rfl,ih ..⟩

theorem pattern_view_independent (F : GroupHash) (P T U : List ℕ) :
    (build F P T).map patternView=(build F P U).map patternView := lemma92PatternPass_from_view F .. 

theorem frozen_independent {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) :
    (seededBuild P [] s).map (freezeLevel a) =
      (seededBuild P T s).map (freezeLevel a) := by
  let f (v : PatternView) : FrozenLevel p :=
    ⟨v.i,v.w,v.c,v.u,v.v,(labels v.nodes).getD 1 default,fR a (leavesOf v.residuals)⟩
  have h := congrArg (List.map f) (pattern_view_independent (seededF s) (rawStr P) [] (rawStr T))
  have hf : f ∘ patternView = freezeLevel a := by funext L; rfl
  simpa only [List.map_map,hf,seededBuild,rawStr,List.map_nil] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.CascadeRoot -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

theorem cascade_root (F : GroupHash) (P T : List ℕ) :
    let L:=lvl (build F P T) 0
    L.T=T.map (fun a => ParseTree.base (Leaf.sym a) true) ∧ L.stackT=[] ∧
      L.AT.getD 0 false=true := by
  let L:=lvl (build F P T) 0
  let P0:=ParseTree.base Leaf.guard false::P.map (fun a=> ParseTree.base (.sym a) true)
  let T0:=T.map (fun a=> ParseTree.base (.sym a) true)
  have core : Core L 1 P0 T0 (false::List.replicate (P.length+1) true)
      (List.replicate (T.length+1) true) [] [] := by
    unfold L build
    rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl
  refine ⟨core.txt,core.tstack,?_⟩
  change L.AT.getD 0 false=true
  rw [core.tbits]
  simp [List.getD]

theorem text_initial_bit (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤ topIndex (build F P T)) :
    (lvl (build F P T) j).AT.getD 0 false=decide (j=0) := by
  cases j with
  | zero => simpa using (cascade_root F P T).2.2
  | succ j =>
    let B:=build F P T
    let L:=lvl B j
    let D:=lvl B (j+1)
    have adj := adjacent F P T j (by omega)
    change Adjacent F L D at adj
    change D.AT.getD 0 false=false
    rw [adj.next.tbits]
    change (groupedBits (paddedBits L.T L.AT L.i L.u L.c L.v)
      ((payload L.T L.AT L.i L.w L.u L.c L.v).length/L.g) L.g).getD 0 false=false
    simp [groupedBits,paddedBits,pad,List.getD]

theorem frozen_at {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (a : ZMod p) (j : ℕ) :
    freezeLevel a (lvl (seededBuild P [] s) j) =
      freezeLevel a (lvl (seededBuild P T s) j) := by
  have h := congrArg (fun l : List (FrozenLevel p) => l.getD j (freezeLevel a default))
    (frozen_independent P T s a)
  simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_map,Option.getD_map] using h

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineCascade -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof OnlineReport

private theorem lemma92OnlineCascade_same_layer {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (j : ℕ) :
    textLayer (lvl (seededBuild P [] s) j)=textLayer (lvl (seededBuild P T s) j) := by
  let f (v : FrozenLevel 1) : TextLayer := ⟨v.index,v.width,v.count,v.triggerU,v.triggerV⟩
  exact congrArg f (frozen_at P T s (0 : ZMod 1) j)

private theorem lemma92OnlineCascade_raw_trace {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) :
    rawEvents T=textTrace (lvl (seededBuild P T s) 0) := by
  obtain ⟨nodes,stack,_⟩ := cascade_root (seededF s) (rawStr P) (rawStr T)
  unfold textTrace
  rw [show (lvl (seededBuild P T s) 0).T=_ from nodes,
    show (lvl (seededBuild P T s) 0).stackT=[] from stack]
  simp [rawEvents,levelTrace,nodeEvents,rawStr,List.map_map,List.flatMap_map,Function.comp_def,
    nodeItems,ParseTree.label]

theorem textCascade_exact {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length)
    (j : ℕ) (hj : j≤ topIndex (seededBuild P T s)) :
    textCascade P s T.length (rawEvents T) j=textTrace (lvl (seededBuild P T s) j) := by
  let B:=seededBuild P T s
  induction j with
  | zero => exact lemma92OnlineCascade_raw_trace P T s
  | succ j ih =>
    let L:=lvl B j
    let D:=lvl B (j+1)
    have hj' : j< topIndex B := by exact hj
    have adj := adjacent (seededF s) (rawStr P) (rawStr T) j hj'
    change Adjacent (seededF s) L D at adj
    have sh := (reachable_shape (seededF s) (rawStr P) (rawStr T) j hj'.le).2
    have follows := (AnnotationProof.level_follows P T s j hj'.le).2
    let e:=canonicalParent σ P.length L.i L.c T.length L.u L.v
    let seed:=levelSeed s L.i (L.g*levelBits σ P.length L.i)
    let finish (q : Fin e.bits → Bool) := let z:=e.out q; Label.node z.1 z.2.1 z.2.2
    have step := runLevel_itemTrace (seededF s) L.T L.stackT L.AT L.u L.v L.c L.i L.w
      (e.init seed) e.step finish adj.distinct (sh.noMarkers _) follows (by
        intro X hX
        have good := canonical_chunks P T s hm hmn hn j hj' L.T L.AT (.inr ⟨rfl,rfl⟩) X hX
        exact congrArg (fun z : List Bool × (ℕ×ℕ) × Bool => Label.node z.1 z.2.1 z.2.2) good)
    rw [textCascade,ih hj'.le,lemma92OnlineCascade_same_layer P T s j]
    change ((runLevel L.u L.v (.marker L.i) L.c (.padding L.w : LeafItem) (decide (j=0))
      (e.init seed) e.step finish (textTrace L)).1).map (LevelEvent.mapDone Prod.fst)=textTrace D
    rw [←text_initial_bit (seededF s) (rawStr P) (rawStr T) j hj'.le]
    unfold textTrace
    rw [adj.next.txt,adj.next.tstack]
    exact step

end ExactPatternStream.ImplementationProof
end

/- Stage.FlatLane -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch
variable {I : Type}

private theorem lemma92FlatLane_unpack_work {b : ℕ} (d : Fin b→Bool) :
    (fun j : Fin b => (List.ofFn d).getD j.val false)=d := by
  funext j
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,j.isLt]

private theorem lemma92FlatLane_packet_map (item : I) {D : Type} (p : FusedPacket D Label) :
    (p.events item).map (LevelEvent.mapDone Prod.fst)=
    List.replicate p.padding (.leaf item)++(p.complete.map Prod.fst).toList.map LevelEvent.done := by
  cases p with
  | mk n x r d => cases x <;> simp [FusedPacket.events,LevelEvent.mapDone]

theorem flat_lane {b : ℕ} (u v marker : Label) (c : ℕ) (item : I)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (q : TriggerState c) (r : ℕ) (d : Fin b→Bool) (bit : Bool) (es : List (LevelEvent I Label)) :
    (events singleFlat (laneStage u v marker c item init step finish (packLane q r d)) es).2=
      (fusedRead u v marker c item init step finish q r (d,bit) es).map (LevelEvent.mapDone Prod.fst) := by
  induction es generalizing q r d bit with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | leaf x =>
      simpa only [events,singleFlat,fusedRead,List.map_cons,LevelEvent.mapDone,List.singleton_append] using
        congrArg (List.cons (LevelEvent.leaf (α:=Label) x)) (ih q r d bit)
    | done a =>
      let p:=fusedPacket c init step finish marker a (triggerHit u v c q a) r d
      let q':=triggerRead u c q a
      have decode : (⟨q.1.val%(c+2),Nat.mod_lt _ (by omega)⟩ : Fin (c+2))=q.1 :=
        Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
      simp only [events,singleFlat,laneStage,packLane,decode,Prod.mk.eta,lemma92FlatLane_unpack_work,
        fusedRead,List.map_append,lemma92FlatLane_packet_map]
      exact congrArg (_ ++ ·) (ih q' p.remaining p.state.1 p.state.2)

theorem flat_lane_level {b : ℕ} (u v marker : Label) (c : ℕ) (item : I)
    (first : Bool) (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool))
    (finish : (Fin b→Bool)→Label) (es : List (LevelEvent I Label)) :
    (events singleFlat (laneStage u v marker c item init step finish
      (packLane (triggerStart c first) (c+1) init)) es).2=
      (runLevel u v marker c item first init step finish es).1.map (LevelEvent.mapDone Prod.fst) := by
  rw [flat_lane (bit:=false),fused_level]

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassAccumulator -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

set_option maxRecDepth 5000 in
theorem text_accumulate {w : ℕ} (Q : Program) (ω : ℕ → BitVec w) (z : Config w)
    (code : ∀ i<8,Q[z.pc+i]?=(textAccumulateCode z.pc)[i]?)
    (limit total width count : ℕ)
    (acc : (z.mem 230).toNat=total) (len : (z.mem 231).toNat=width)
    (cap : (z.mem 232).toNat=limit) (mult : (z.mem 21).toNat=count)
    (bounded : total≤ limit) (positive : 0< width)
    (fitLimit : 2*limit<2^w) (fitCount : 2*count<2^w) :
    ∃ t, let d:=run Q ω z t
      d.pc=z.pc+8 ∧ (d.mem 230).toNat=min limit (total+count*width) ∧
      d.input=z.input ∧ d.output=z.output ∧ d.coinPos=z.coinPos ∧
      (∀ i, i≠230 → i≠233 → d.mem i=z.mem i) ∧
      d.written=insert 230 (insert 233 z.written) := by
  have f0 : Q[z.pc]?=some (.sub 233 232 230) := by simpa [textAccumulateCode] using code 0 (by decide)
  have f1 : Q[z.pc+1]?=some (.udiv 233 233 231) := code 1 (by decide)
  have f2 : Q[z.pc+2]?=some (.sub 233 233 21) := code 2 (by decide)
  have f3 : Q[z.pc+3]?=some (.bltz 233 (z.pc+7)) := code 3 (by decide)
  have f4 : Q[z.pc+4]?=some (.mul 233 21 231) := code 4 (by decide)
  have f5 : Q[z.pc+5]?=some (.add 230 230 233) := code 5 (by decide)
  have f6 : Q[z.pc+6]?=some (.jmp (z.pc+8)) := code 6 (by decide)
  have f7 : Q[z.pc+7]?=some (.bor 230 232 232) := code 7 (by decide)
  let room := z.mem 232-z.mem 230
  let quot := room/z.mem 231
  have left : room.toNat=limit-total := by
    exact (BitVec.toNat_sub_of_not_usubOverflow (by
      simp [BitVec.usubOverflow,cap,acc,bounded])).trans (by rw [cap,acc])
  have div : quot.toNat=(limit-total)/width := by rw [show quot.toNat=room.toNat/(z.mem 231).toNat from rfl,left,len]
  have small : 2*quot.toNat<2^w := by
    rw [div]
    have := Nat.div_le_self (limit-total) width
    omega
  have sign : (quot-z.mem 21).msb=decide ((limit-total)/width< count) := by
    rw [signed_compare quot (z.mem 21) small (by rwa [mult]),div,mult]
  by_cases overflow : (limit-total)/width< count
  · have excess : limit-total < count*width := (Nat.div_lt_iff_lt_mul positive).mp overflow
    have activate : (((z.mem 232-z.mem 230)/z.mem 231)-z.mem 21).msb=true :=
      sign.trans (decide_eq_true overflow)
    refine ⟨5,?_⟩
    simp [run,Function.iterate_succ_apply',step,Config.assign,f0,f1,f2,f3,f7,
      activate,cap,Nat.min_eq_left (by omega : limit≤ total+count*width)]
    intro i h₁ h₂
    simp [Function.update_of_ne,h₁,h₂]
  · have product : count*width≤ limit-total := (Nat.le_div_iff_mul_le positive).mp (by omega)
    have inactive : (((z.mem 232-z.mem 230)/z.mem 231)-z.mem 21).msb=false :=
      sign.trans (decide_eq_false overflow)
    have prodVal : (z.mem 21*z.mem 231).toNat=count*width := by
      rw [BitVec.toNat_mul,mult,len,Nat.mod_eq_of_lt (by omega)]
    have sumVal : (z.mem 230+(z.mem 21*z.mem 231)).toNat=total+count*width := by
      rw [BitVec.toNat_add,acc,prodVal,Nat.mod_eq_of_lt (by omega)]
    refine ⟨7,?_⟩
    simp [run,Function.iterate_succ_apply',step,Config.assign,f0,f1,f2,f3,f4,f5,f6,
      inactive,sumVal,Nat.min_eq_right (by omega : total+count*width≤ limit)]
    intro i h₁ h₂
    simp [Function.update_of_ne,h₁,h₂]

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPacket -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport Dispatch

theorem text_packet_rows {S : Type} (limit : ℕ) (fs : List (FlatStage LeafItem S))
    (rows : PaddingRows fs) (x : Option Label) (total : ℕ) :
    PaddingRows (textPacket limit fs x total).1 := by
  induction fs generalizing x total with
  | nil => cases x <;> exact rows
  | cons f fs ih =>
    cases x with
    | none => exact rows
    | some x =>
      let z := f.update f.state x
      let amt := min limit (total+z.2.1*padWidth f.item)
      intro g hg
      change g∈{f with state:=z.1}::(textPacket limit fs z.2.2 amt).1 at hg
      rcases List.mem_cons.mp hg with first | later
      · subst g; exact rows f List.mem_cons_self
      · exact ih (fun v hv => rows v (List.mem_cons_of_mem _ hv)) z.2.2 amt g later

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassScanTypes -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem TextPassFrame.trans {w base : ℕ} {arena : Finset ℕ} {a b c : Config w}
    (ab : TextPassFrame base arena a b) (bc : TextPassFrame base arena b c) :
    TextPassFrame base arena a c :=
  ⟨bc.input.trans ab.input,bc.output.trans ab.output,bc.coins.trans ab.coins,
   bc.space.trans (Finset.union_subset ab.space Finset.subset_union_right),
   fun j hj=>(bc.caller j hj).trans (ab.caller j hj)⟩

end ExactPatternStream.MachineProof
end

/- Stage.FlatText -/
section
namespace ExactPatternStream.ImplementationProof
open Dispatch OnlineReport

theorem trainedLane_events {σ m : ℕ} (n : ℕ) (s : Seeds σ m) (j : ℕ) (d : TextLayer)
    (es : List TextEvent) :
    (events singleFlat (trainedLane n s j d) es).2=textStep n s j d es := by
  unfold trainedLane textStep
  exact flat_lane_level ..

private theorem lemma92FlatText_flat_append (fs gs : List (FlatStage LeafItem LaneMemory)) (es : List TextEvent) :
    flatSequence (fs++gs) es=flatSequence gs (flatSequence fs es) := by
  induction fs generalizing es with
  | nil => rfl
  | cons f fs ih => exact ih _

theorem lanes_model {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n j : ℕ) (es : List TextEvent) :
    flatSequence (lanes P s n j) es=textCascade P s n es j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lanes,lemma92FlatText_flat_append,ih]
    exact trainedLane_events ..

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassPacked -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem text_bits_frame {w base start : ℕ} {a b : ℕ→BitVec w} {bits : List Bool}
    (old : textBitsAt a base start bits) (same : ∀ j,base≤ j → b j=a j) :
    textBitsAt b base start bits := by
  intro i hi
  calc
    readBit b base (start+i)=readBit a base (start+i) := by
      simp only [readBit,same _ (Nat.le_add_right ..)]
    _=_ := old i hi

theorem text_row_at {α : Type} (ls : List α) (f : α) (fs : List α) : (ls++f::fs)[ls.length]?=some f := by
  simp [List.getElem?_append_right]

end ExactPatternStream.MachineProof
end

/- Stage.TextPassPackedUpdate -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

private theorem lemma92TextPassPackedUpdate_set_at_split {α : Type} (ls : List α) (v old : α) (fs : List α) :
    (ls++old::fs).set ls.length v=ls++v::fs := by
  induction ls with
  | nil => rfl
  | cons x xs ih => exact congrArg (x::·) ih

theorem packed_text_row_change {S : Type} {w σ m n base height : ℕ} {counts widths : ℕ→ℕ}
    {meaning after : ℕ→FlatStage LeafItem S→List Bool→Prop} (a b : Config w)
    (ls : List (FlatStage LeafItem S)) (old f : FlatStage LeafItem S) (fs : List (FlatStage LeafItem S))
    (state : TextPackedRows σ m n base height counts widths meaning (ls++old::fs) a.mem)
    (other : ∀ j,j≠ls.length → ∀ row bytes,meaning j row bytes → after j row bytes)
    (pres : padWidth f.item=padWidth old.item) (bits : List Bool)
    (size : bits.length=countPayloadBits σ m n ls.length (counts ls.length)) (rep : after ls.length f bits) :
    let rowBits:=countRecordBits σ m n counts
    let begin:=startBit rowBits ls.length+(countHeader (counts ls.length)).length
    textBitsAt b.mem base begin bits →
    (∀ bit,bit< begin ∨ begin+bits.length≤ bit → readBit b.mem base bit=readBit a.mem base bit) →
    TextPackedRows σ m n base height counts widths after (ls++f::fs) b.mem := by
  intro rowBits start payload outside
  rw [←lemma92TextPassPackedUpdate_set_at_split ls f old fs]
  let stages:=ls++old::fs
  let target:=ls.length
  have select : stages[target]?=some old := text_row_at ..
  have lin (i : ℕ) : startBit rowBits (i+1)=startBit rowBits i+
      (countHeader (counts i)).length+countPayloadBits σ m n i (counts i) := by
    rw [startBit_succ];simp only [rowBits,countRecordBits,Nat.add_assoc]
  have stop : start+bits.length=startBit rowBits (target+1) := by
    rw [lin,size]
  refine ⟨(List.length_set).trans state.1,?_⟩
  intro i stage hi
  by_cases eq : target=i
  · subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp select).1] at hi
    cases hi
    have oldRow:=state.2 target old select
    exact ⟨pres.trans oldRow.width,fun j hj=>
      (outside _ (Or.inl (Nat.add_lt_add_left hj _))).trans (oldRow.header j hj),bits,size,rep,payload⟩
  · rw [List.getElem?_set_ne eq] at hi
    obtain ⟨wid,header,data,length,rel,body⟩:=state.2 i stage hi
    have away (bit : ℕ) (lower : startBit rowBits i≤ bit) (upper : bit< startBit rowBits (i+1)) :
        readBit b.mem base bit=readBit a.mem base bit := by
      apply outside
      rcases lt_or_gt_of_ne eq with ih | ih
      · right
        rw [stop]
        exact (startBit_mono rowBits ih).trans lower
      · left
        exact (upper.trans_le (startBit_mono rowBits ih)).trans_le (Nat.le_add_right ..)
    refine ⟨wid,?_,data,length,other i (Ne.symm eq) stage data rel,?_⟩
    · intro j hj
      apply Eq.trans _ (header j hj)
      apply away _ (Nat.le_add_right ..)
      rw [lin]
      omega
    · intro j hj
      apply Eq.trans _ (body j hj)
      apply away
      · dsimp only [rowBits];omega
      · rw [lin];dsimp only [rowBits];omega

end ExactPatternStream.MachineProof
end

/- Stage.TextPassRowAdapter -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem packed_child_to_next_row {S : Type} {w σ m n base h limit entry countPC : ℕ} {Q : Program} (ω : ℕ→BitVec w)
    (counts widths : ℕ→ℕ) (meaning after : ℕ→FlatStage LeafItem S→List Bool→Prop) (arena : Finset ℕ)
    (low : Finset.range 234⊆arena) (safe : 234≤ base)
    (ls : List (FlatStage LeafItem S)) (f : FlatStage LeafItem S) (fs : List (FlatStage LeafItem S))
    (other : ∀ j,j≠ls.length → ∀ g bytes,meaning j g bytes → after j g bytes)
    (x : Label) (tot : ℕ) (wide : 0< widths ls.length) (capSigned : 2*limit<2^w)
    (paddingSigned : 2*(f.update f.state x).2.1<2^w)
    (add : ∀ j<8,Q[countPC+j]?=(textAccumulateCode countPC)[j]?) :
    let i:=ls.length
    let c:=counts i
    let start:=startBit (countRecordBits σ m n counts) i+(countHeader c).length
    let dt:=Nat.clog 2 (c+2)
    let first:=start+2*countHashBits σ m i c+2*levelBits σ m i+(3*dt+1)
    (∀ (a : Config w) (bytes : List Bool),a.pc=entry →
      bytes.length=countPayloadBits σ m n i c → meaning i f bytes → HeaderImage a base start bytes →
      Coded σ m i x → TextParsedRow σ m i c base start (packedLabelWord w σ m i x) a.mem →
      PadParameters w (kCnt σ m) base first (slotBits (kCnt σ m) n) dt a → (a.mem 33).toNat=c+2 →
      ∃ d,Reach Q ω a d ∧ d.pc=countPC ∧ TextChildRecordResult σ m n base i c after f x start arena a d) →
    TextRowEvaluatorBetween Q ω σ m n base h limit entry (countPC+8) counts widths
      (TextPackedRows σ m n base h counts widths meaning) (TextPackedRows σ m n base h counts widths after) arena ls f fs x tot := by
  intro i c start dt first once a
  intro idx cc origin depth off pc len bank coded parsed params arity amount node cap bound child
  have row:=bank.2 ls.length f (text_row_at ls f fs)
  obtain ⟨bytes,size,rel,body⟩:=row.payload
  obtain ⟨d,path,dp,res⟩:=once a bytes pc size rel body coded parsed params arity
  obtain ⟨data,ds,dr,dh,ext⟩:=res.record
  have dBank := packed_text_row_change a d ls f {f with state:=child.1} fs bank other rfl data ds dr dh ext
  have kept (j : ℕ) (lo : 230≤ j) (hi : j≤232) := congrArg BitVec.toNat
    (res.constants j lo (by omega) (by omega) (by omega))
  obtain ⟨tm,ep,total,inp,out,coins,keep,slots⟩:=text_accumulate Q ω d (dp ▸ add)
    limit tot (widths i) child.2.1 ((kept _ (by decide) (by decide)).trans amount)
    ((kept _ (by decide) (by decide)).trans node) ((kept _ (by decide) (by decide)).trans cap)
    res.padding bound wide capSigned paddingSigned
  let e:=run Q ω d tm
  have heap (j : ℕ) (hj : base≤ j) : e.mem j=d.mem j := keep j (by omega) (by omega)
  have rows : TextPackedRows σ m n base h counts widths after (ls++{f with state:=child.1}::fs) e.mem := by
    refine ⟨dBank.1,?_⟩
    intro j g hg
    obtain ⟨width,head,buf,bsize,br,contents⟩:=dBank.2 j g hg
    exact ⟨width,text_bits_frame head heap,buf,bsize,br,text_bits_frame contents heap⟩
  have used : e.written⊆d.written∪arena := by
    rw [slots]
    exact Finset.insert_subset (Finset.mem_union_right _ (low (by decide))) (Finset.insert_subset
      (Finset.mem_union_right _ (low (by decide))) Finset.subset_union_left)
  have fut : TextPassFrame base arena d e := ⟨inp,out,coins,used,fun j hj=> keep j
    (by unfold textProtected at hj;omega) (by unfold textProtected at hj;omega)⟩
  refine ⟨e,path.trans ⟨tm,rfl⟩,ep.trans (congrArg (·+8) dp),rows,total, (keep 22 (by decide) (by decide)).trans res.parent,?_,?_,res.frame.trans fut⟩
  · intro y hy
    obtain ⟨v,bit,code⟩:=res.label y hy
    exact ⟨(keep 37 (by decide) (by decide)).trans v,(keep 44 (by decide) (by decide)).trans bit,code⟩
  · intro j lo hi
    exact (keep j (by omega) (by omega)).trans (res.constants j (by omega) (by omega) (by omega) hi)

end ExactPatternStream.MachineProof
end

/- Stage.TextPassMixed -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks ImplementationProof PackedRAM CounterProof SoundProof OnlineReport

theorem mixed_text_other {S : Type} (before after : TextRowMeaning S) (cut j : ℕ) (ne : j≠cut) :
    mixedTextMeaning before after cut j=mixedTextMeaning before after (cut+1) j := by
  simp only [mixedTextMeaning,show (j< cut ↔ j< cut+1) by omega]

end ExactPatternStream.MachineProof
end

/- Stage.TrainingPaddingTotal -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem packet_expanded_padding {S : Type} (fs : PatternBank S) (rows : PaddingRows fs)
    (limit : ℕ) (parent : Option Label) (total : ℕ) (bounded : total≤ limit) :
    let spec:=packetSweep fs parent
    let actual:=textPacket limit fs parent total
    actual.1=spec.1 ∧ actual.2.1=min limit (total+(spec.2.leaves.flatMap LeafItem.expand).length) ∧
      actual.2.2=spec.2.parent := by
  have repeated (item : LeafItem) (n : ℕ) :
      ((List.replicate n item).flatMap LeafItem.expand).length=n*item.expand.length := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.replicate_succ,List.flatMap_cons,List.length_append,ih,Nat.succ_mul];omega
  induction fs generalizing parent total with
  | nil => cases parent <;> exact ⟨rfl,(min_eq_right bounded).symm,rfl⟩
  | cons f fs ih =>
    cases parent with
    | none => exact ⟨rfl,(min_eq_right bounded).symm,rfl⟩
    | some x =>
      let z:=f.update f.state x
      let next:=min limit (total+z.2.1*padWidth f.item)
      have tail : PaddingRows fs:=fun g hg=> rows g (List.mem_cons_of_mem _ hg)
      obtain ⟨st,sum,last⟩:=ih tail z.2.2 next (Nat.min_le_left ..)
      have width : f.item.expand.length=padWidth f.item := by
        have eq:=rows f List.mem_cons_self
        conv_lhs => rw [eq]
        simp [LeafItem.expand]
      change _ ∧ (textPacket limit fs z.2.2 next).2.1 =
        min limit (total+((List.replicate z.2.1 f.item++(packetSweep fs z.2.2).2.leaves).flatMap LeafItem.expand).length) ∧ _
      let updated : FlatStage LeafItem S:={f with state:=z.1}
      refine ⟨congrArg (List.cons updated) st,?_,last⟩
      rw [sum,List.flatMap_append,List.length_append,repeated,width]
      dsimp only [next]
      omega

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingLanePrefix -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem packet_take_lanes {I S : Type} (fs : List (FlatStage I S)) (parent : Option Label) (i : ℕ) :
    (packetSweep fs parent).1.take i=(packetSweep (fs.take i) parent).1 := by
  induction fs generalizing parent i with
  | nil => cases parent <;> simp [packetSweep]
  | cons f fs ih =>
    cases parent with
    | none => simp [packetSweep]
    | some x =>
      cases i with
      | zero => rfl
      | succ j => exact congrArg (List.cons _) (ih (f.update f.state x).2.2 j)

end ExactPatternStream.ImplementationProof
end

/- Stage.TextLanePrefix -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

private theorem lemma92TextLanePrefix_compile_stage_range {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n h : ℕ) :
    let B:=seededBuild P [] s
    compileLayers s n ((List.range h).map (fun j=> textLayer (lvl B j)))=lanes P s n h := by
  induction h with
  | zero => rfl
  | succ j ih =>
    dsimp only at ih ⊢
    simp only [List.range_succ,List.map_append,List.map_singleton,compileLayers,List.zipIdx_append,
      List.length_map,List.length_range,Nat.zero_add,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,
      List.map_nil,lanes] at ih ⊢
    rw [ih]

theorem public_text_initial_lanes {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) :
    let pat:=learnPattern s a T.length (rawEvents P)
    compileLayers s T.length pat.layers=lanes P s T.length (topIndex (seededBuild P T s)) := by
  intro pat
  have layer (j : ℕ) : textLayer (lvl (seededBuild P T s) j)=textLayer (lvl (seededBuild P [] s) j) := by
    let f (v : FrozenLevel p) : TextLayer:=⟨v.index,v.width,v.count,v.triggerU,v.triggerV⟩
    exact congrArg f (frozen_at P T s a j).symm
  rw [show pat=learnedView a (seededBuild P T s) 0 from learnPattern_correct P T s a hm mn twice]
  simp only [learnedView,Nat.sub_zero,←List.range_eq_range',layer]
  exact lemma92TextLanePrefix_compile_stage_range .. 

private theorem lemma92TextLanePrefix_initial_lane_length {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n h : ℕ) :
    (lanes P s n h).length=h := by
  induction h with
  | zero => rfl
  | succ j ih => simp [lanes,ih]

theorem take_initial_lanes {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length)
    (n i h : ℕ) (hi : i≤ h) : (lanes P s n h).take i=lanes P s n i := by
  induction h with
  | zero =>
    obtain rfl : i=0:=by omega
    rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i;exact List.take_of_length_le (lemma92TextLanePrefix_initial_lane_length ..).le
    · rw [lanes,List.take_append_of_le_length (by rw [lemma92TextLanePrefix_initial_lane_length];omega),ih (by omega)]

end ExactPatternStream.ImplementationProof
end

/- Stage.PacketVisitOrdinal -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch MachineProof

theorem packet_append_parent {I S : Type} (as bs : List (FlatStage I S)) (x : Option Label) :
    (packetSweep (as++bs) x).2.parent=(packetSweep bs (packetSweep as x).2.parent).2.parent := by
  induction as generalizing x with
  | nil => cases x <;> rfl
  | cons f fs ih =>
    cases x with
    | none => simp [packetSweep]
    | some x => exact ih (f.update f.state x).2.2

theorem visited_carry {S : Type} {limit : ℕ} {initial : List (FlatStage LeafItem S)} {input : Label}
    {ls fs x tot} (run : TextVisit limit initial input ls fs x tot) :
    ∃ before,initial=before++fs ∧ before.length=ls.length ∧
      (packetSweep before (some input)).2.parent=x := by
  induction run with
  | start => exact ⟨[],rfl,rfl,rfl⟩
  | @next ls f fs x tot step ih =>
    obtain ⟨before,bank,len,carry⟩:=ih
    refine ⟨before++[f],?_,?_,?_⟩
    · simpa using bank
    · simp [len]
    · rw [packet_append_parent,carry]
      cases he:(f.update f.state x).2.2 <;> simp [packetSweep,he]

theorem visited_take_carry {S : Type} {limit : ℕ} {initial : List (FlatStage LeafItem S)} {input : Label}
    {ls fs x tot} (run : TextVisit limit initial input ls fs x tot) :
    ls.length ≤ initial.length ∧ (packetSweep (initial.take ls.length) (some input)).2.parent=x := by
  obtain ⟨before,rfl,len,carry⟩:=visited_carry run
  rw [←len]
  simpa using carry

end ExactPatternStream.ImplementationProof
end

/- Stage.OnlineArrivalPosition -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

private theorem lemma92OnlineArrivalPosition_erase_reader (u v z : Label) (c : ℕ) (S : List Label) (fresh : z∉S)
    (q : TriggerState c) (r : Fin (c+2)) :
    erase (readPadded u v z c q r S).1 z=S := by
  induction S generalizing q r with
  | nil => rfl
  | cons a S ih =>
    have ne : a≠z:=by intro e;exact fresh (by simp [e])
    have rest : z∉S:=by intro m;exact fresh (List.mem_cons_of_mem _ m)
    cases hit:triggerHit u v c q a with
    | false => simpa [readPadded,hit,padEmit,erase,ne] using ih rest (triggerRead u c q a) (padResidue c ((r.val:ℤ)-1))
    | true => simpa [readPadded,hit,padEmit,erase,List.filter_append,List.filter_replicate,ne] using ih rest (triggerRead u c q a) (padResidue c (-1))

private theorem lemma92OnlineArrivalPosition_same_boundary (z : Label) (xs ys : List Label) (a b : Label) (tail rest : List Label)
    (ha : a≠z) (hb : b≠z) (whole : xs++a::tail=ys++b::rest)
    (counts : (erase xs z).length=(erase ys z).length) : xs.length=ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have eq : a=y:=(List.cons.inj whole).1
      subst y
      simp [erase,ha] at counts
  | cons x xs ih =>
    cases ys with
    | nil =>
      have eq : x=b:=(List.cons.inj whole).1
      subst x
      simp [erase,hb] at counts
    | cons y ys =>
      obtain ⟨rfl,cut⟩:=List.cons.inj whole
      have eq : (erase xs z).length=(erase ys z).length:=by
        by_cases same : x=z <;> simpa [erase,same] using counts
      simp [ih ys cut eq]

theorem reader_arrival_position (S : List Label) (A : List Bool) (u v z : Label) (c : ℕ) (hne : u≠v)
    (fresh : z∉S) (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default))
    (k : ℕ) (hk : k≤ S.length) :
    let q:=triggerStart c (A.getD 0 false)
    let r:=padResidue c (-1)
    (readPadded u v z c q r (S.take k)).1.length=padRho S A u c v k := by
  intro q r
  let ρ:=padRho S A u c v
  let X:=expand S ρ z
  let ys:=(readPadded u v z c q r (S.take k)).1
  have full : (readPadded u v z c q r S).1=X:=
    (congrArg Prod.fst (readPadded_of_following S A u v z c hne follows)).trans (pad_as_expand S A u v z c hne fresh)
  have Xlen : X.length=ρ S.length:=by simp [X,expand]
  by_cases endPos : k=S.length
  · subst k;rw [List.take_length,full];exact Xlen
  have live : k< S.length:=by omega
  have mono : StrictMono ρ:=rho_strict ..
  have raw : S[k]≠z:=by intro h;exact fresh (h ▸ List.getElem_mem live)
  have before : ρ k< X.length:=Xlen ▸ mono live
  have copied : X[ρ k]=S[k]:=by
    have eq : X.getD (ρ k) z=S.getD k z:=expand_eq S ρ z mono live
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem before,List.getElem?_eq_getElem live,Option.getD_some] using eq
  let cur:=(S.take k).foldl (padNext u v c) (q,r)
  have split:=congrArg Prod.fst (readPadded_append u v z c (S.take k) (S.drop k) q r)
  change (readPadded u v z c q r (S.take k++S.drop k)).1=ys++(readPadded u v z c cur.1 cur.2 (S.drop k)).1 at split
  rw [List.take_append_drop,full,List.drop_eq_getElem_cons live] at split
  obtain ⟨rest,rem⟩ : ∃ rest, X=ys++(S[k]::rest):=by
    cases hit:triggerHit u v c cur.1 S[k] <;> simp [readPadded,hit,padEmit,List.append_assoc] at split <;> exact ⟨_,split⟩
  have h0 : ρ 0=0:=by dsimp [ρ,padRho];cases trigOcc S A u c v <;> simp [padShift]
  have left : erase ys z=S.take k:=lemma92OnlineArrivalPosition_erase_reader u v z c (S.take k) (fun h=> fresh (List.mem_of_mem_take h)) q r
  have right:=erase_before S ρ z k mono h0 fresh hk
  have atX:=List.take_append_drop (ρ k) X
  rw [List.drop_eq_getElem_cons before,copied] at atX
  have eq:=lemma92OnlineArrivalPosition_same_boundary z ys (X.take (ρ k)) S[k] S[k] rest (X.drop (ρ k+1)) raw raw (rem.symm.trans atX.symm)
    (congrArg List.length (left.trans right.symm))
  simpa only [List.length_take,Nat.min_eq_left before.le] using eq

theorem reader_arrival_span (S : List Label) (A : List Bool) (u v z : Label) (c : ℕ) (hne : u≠v)
    (fresh : z∉S) (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default))
    (k : ℕ) (hk : k< S.length) :
    let ρ:=padRho S A u c v
    let q:=triggerStart c (A.getD 0 false)
    let r:=padResidue c (-1)
    let cur:=(S.take k).foldl (padNext u v c) (q,r)
    ρ (k+1)=ρ k+1+(if triggerHit u v c cur.1 S[k] then cur.2.val else 0) := by
  intro ρ q r cur
  have prev:=reader_arrival_position S A u v z c hne fresh follows k hk.le
  have next:=reader_arrival_position S A u v z c hne fresh follows (k+1) hk
  change _=ρ k at prev
  change _=ρ (k+1) at next
  rw [←next,List.take_succ_eq_append_getElem hk,readPadded_append,List.length_append,prev]
  change ρ k+(readPadded u v z c cur.1 cur.2 [S[k]]).1.length=_
  cases hit:triggerHit u v c cur.1 S[k] <;> simp [readPadded,hit,padEmit] <;> omega

end ExactPatternStream.ImplementationProof
end

/- Stage.ArrivalGroupCursor -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

private theorem lemma92ArrivalGroupCursor_step_residue (c : ℕ) (r : Fin (c+2)) :
    (padResidue c ((r.val:ℤ)-1)).val=(if r.val=0 then c+1 else r.val-1) := by
  have e:=fused_countdown c () (fun _ _=>()) (fun _=>()) .guard .guard false r ()
  cases h:r.val with
  | zero => simpa only [h,Nat.cast_zero,zero_sub,if_true,neg_mul,one_mul] using pad_reset c
  | succ n =>
    simpa [padEmit,fusedPacket,h] using e.symm

theorem reader_group_cursor (S : List Label) (u v z : Label) (c : ℕ) (first : Bool) (k : ℕ) (hk : k≤ S.length) :
    let q:=triggerStart c first
    let r:=padResidue c (-1)
    let cur:=(S.take k).foldl (padNext u v c) (q,r)
    let used:=(readPadded u v z c q r (S.take k)).1.length
    used%(c+2)+cur.2.val=c+1 := by
  intro q r cur used
  induction k with
  | zero => simpa [cur,used,r,readPadded] using pad_reset c
  | succ k ih =>
    have live : k< S.length:=hk
    let old:=(S.take k).foldl (padNext u v c) (q,r)
    let pre:=(readPadded u v z c q r (S.take k)).1.length
    have sum : pre%(c+2)+old.2.val=c+1:=ih live.le
    have cstep : cur=padNext u v c old S[k]:=by
      change (S.take (k+1)).foldl (padNext u v c) (q,r)=_
      rw [List.take_succ_eq_append_getElem live,List.foldl_append];rfl
    have ustep : used=pre+(readPadded u v z c old.1 old.2 [S[k]]).1.length:=by
      change (readPadded u v z c q r (S.take (k+1))).1.length=_
      rw [List.take_succ_eq_append_getElem live,readPadded_append,List.length_append]
    rw [cstep,ustep]
    cases hit:triggerHit u v c old.1 S[k] with
    | true =>
      simp only [padNext,readPadded,hit,padEmit,if_true,List.nil_append,List.append_nil,List.length_cons,
        List.length_replicate,pad_reset]
      rw [←Nat.mod_add_mod]
      rw [show pre%(c+2)+(old.2.val+1)=c+2 by omega,Nat.mod_self,zero_add]
    | false =>
      simp only [padNext,readPadded,hit,padEmit,Bool.false_eq_true,if_false,List.append_nil,List.length_cons,
        List.length_nil,zero_add,lemma92ArrivalGroupCursor_step_residue]
      rw [←Nat.mod_add_mod]
      by_cases done : old.2.val=0
      · rw [if_pos done,show pre%(c+2)+1=c+2 by omega,Nat.mod_self,zero_add]
      · rw [if_neg done,Nat.mod_eq_of_lt (show pre%(c+2)+1< c+2 by omega)]
        omega

theorem reader_canonical_group_cursor (S : List Label) (A : List Bool) (u v z : Label) (c : ℕ) (hne : u≠v)
    (fresh : z∉S) (follows : ∀ j, 1≤ j → j≤ S.length → A.getD j false=alphaOf (S.getD (j-1) default))
    (k : ℕ) (hk : k≤ S.length) :
    let ρ:=padRho S A u c v
    let cur:=(S.take k).foldl (padNext u v c) (triggerStart c (A.getD 0 false),padResidue c (-1))
    ρ k%(c+2)+cur.2.val=c+1 ∧ (ρ k/(c+2))*(c+2)+(c+1-cur.2.val)=ρ k := by
  intro ρ cur
  have actual:=reader_group_cursor S u v z c (A.getD 0 false) k hk
  have pos:=reader_arrival_position S A u v z c hne fresh follows k hk
  dsimp only at pos actual
  rw [pos] at actual
  change ρ k%(c+2)+cur.2.val=c+1 at actual
  refine ⟨actual,?_⟩
  rw [show c+1-cur.2.val=ρ k%(c+2) by omega,Nat.mul_comm,Nat.div_add_mod]

end ExactPatternStream.ImplementationProof
end

/- Stage.PublicRowHistory -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem packet_append_bank {I S : Type} (as bs : List (FlatStage I S)) (x : Option Label) :
    (packetSweep (as++bs) x).1=(packetSweep as x).1++(packetSweep bs (packetSweep as x).2.parent).1 := by
  induction as generalizing x with
  | nil => cases x <;> rfl
  | cons f fs ih =>
    cases x with
    | none => simp [packetSweep]
    | some x => exact congrArg (List.cons _) (ih (f.update f.state x).2.2)

theorem packet_length {I S : Type} (fs : List (FlatStage I S)) (x : Option Label) :
    (packetSweep fs x).1.length=fs.length := by
  induction fs generalizing x with
  | nil => cases x <;> rfl
  | cons f fs ih => cases x <;> simp [packetSweep,ih]

private theorem lemma92PublicRowHistory_no_leaf_completion (items : List LeafItem) :
    (items.map (LevelEvent.leaf (α:=Label))).filterMap LevelEvent.done?=[] := by
  induction items <;> simp [*]

theorem packet_completions (q : TopPacket LeafItem) :
    q.trace.filterMap LevelEvent.done?=q.parent.toList := by
  simp only [TopPacket.trace,List.filterMap_append,lemma92PublicRowHistory_no_leaf_completion,List.nil_append]
  cases q.parent <;> rfl

private theorem lemma92PublicRowHistory_flat_empty {S : Type} (fs : PatternBank S) : flatSequence fs []=[] := by
  induction fs <;> simp [flatSequence,events, *]

theorem row_bank_history {σ : ℕ} {S : Type} (xs : List (Fin σ)) (lower : PatternBank S)
    (f : FlatStage LeafItem S) (upper : PatternBank S) :
    let labels:=(flatSequence lower (rawEvents xs)).filterMap LevelEvent.done?
    let final:=labels.foldl (fun row x=> advanceRow row (some x)) f
    ∃ tail,rowBankRun Fin.val (lower++f::upper) xs=rowBankRun Fin.val lower xs++final::tail := by
  induction xs generalizing lower f upper with
  | nil => exact ⟨upper,by simp [rawEvents,lemma92PublicRowHistory_flat_empty,rowBankRun]⟩
  | cons x xs ih =>
    let pack:=packetSweep lower (some (.raw x.val))
    let updated:=advanceRow f pack.2.parent
    obtain ⟨rest,bank⟩ : ∃ rest,(packetSweep (lower++f::upper) (some (.raw x.val))).1=
        pack.1++updated::rest:=by
      rw [packet_append_bank]
      change ∃ rest,pack.1++(packetSweep (f::upper) pack.2.parent).1=pack.1++updated::rest
      cases c:pack.2.parent <;> simp [updated,c,advanceRow,packetSweep]
    have cut : flatSequence lower (rawEvents (x::xs))=
      .leaf (.one (.sym x.val))::(pack.2.trace++flatSequence pack.1 (rawEvents xs)):=bank_cut _ _ _
    have labs : (flatSequence lower (rawEvents (x::xs))).filterMap LevelEvent.done?=
      pack.2.parent.toList++(flatSequence pack.1 (rawEvents xs)).filterMap LevelEvent.done?:=by
      rw [cut];simp [List.filterMap_append,packet_completions]
    obtain ⟨tail,shape⟩:=ih pack.1 updated rest
    refine ⟨tail,?_⟩
    simp only [rowBankRun,List.foldl_cons,bank,labs,List.foldl_append] at shape ⊢
    have head : pack.2.parent.toList.foldl (fun row x=> advanceRow row (some x)) f=updated:=by
      cases c:pack.2.parent <;> simp [updated,c,advanceRow]
    rw [head]
    exact shape

theorem row_run_length {σ S : Type} (encode : σ→ℕ) (fs : PatternBank S) (xs : List σ) :
    (rowBankRun encode fs xs).length=fs.length := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (packet_length ..)

theorem row_bank_text_state {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p) (j : ℕ) :
    let pat:=learnPattern s a T.length (rawEvents P)
    let fs:=compileLayers s T.length pat.layers
    (publicTextPacketState P T s a j).1=rowBankRun Fin.val fs (T.take j) := by
  intro pat fs
  have start : PaddingRows fs:=by
    intro f hf
    obtain ⟨row,_,rfl⟩:=List.mem_map.mp hf
    rfl
  have go (xs : List (Fin σ)) (bank : PatternBank LaneMemory) (r : BareLatch p pat.count) (rows : PaddingRows bank) :
      (xs.foldl (packetTextTick a pat.residual pat.symbol) (bank,r)).1=rowBankRun Fin.val bank xs:=by
    induction xs generalizing bank r with
    | nil => rfl
    | cons v vs ih =>
      let z:=packetTextTick a pat.residual pat.symbol (bank,r) v
      have eq : z.1=(packetSweep bank (some (.raw v.val))).1:=
        (packet_expanded_padding bank rows pat.residual.1 _ 0 (Nat.zero_le _)).1
      exact (ih z.1 z.2 (text_packet_rows _ _ rows _ _)).trans (congrArg (fun b=> rowBankRun Fin.val b vs) eq)
  exact go _ fs _ start

end ExactPatternStream.ImplementationProof
end

/- Stage.TextChildHistory -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem flat_sequence_prefix {σ : ℕ} {S : Type} (fs : PatternBank S) (xs ys : List (Fin σ)) :
    flatSequence fs (rawEvents (xs++ys))=
      flatSequence fs (rawEvents xs)++flatSequence (rowBankRun Fin.val fs xs) (rawEvents ys) := by
  induction xs generalizing fs with
  | nil =>
    have h (gs : PatternBank S) : flatSequence gs []=[]:=by induction gs <;> simp [flatSequence,events, *]
    simp [rawEvents,rowBankRun,h]
  | cons x xs ih =>
    let q:=packetSweep fs (some (.raw x.val))
    change flatSequence fs (.leaf (.one (.sym x.val))::.done (.raw x.val)::rawEvents (xs++ys))=
      flatSequence fs (.leaf (.one (.sym x.val))::.done (.raw x.val)::rawEvents xs)++
        flatSequence (rowBankRun Fin.val q.1 xs) (rawEvents ys)
    rw [bank_cut,bank_cut,ih]
    simp [q,List.append_assoc]

theorem row_bank_take {σ S : Type} (encode : σ→ℕ) (fs : PatternBank S) (xs : List σ) (i : ℕ) :
    (rowBankRun encode fs xs).take i=rowBankRun encode (fs.take i) xs := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    change (rowBankRun encode (packetSweep fs _).1 xs).take i=_
    rw [ih,packet_take_lanes]
    rfl

theorem text_history_prefix {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (hi : i≤ topIndex (seededBuild P T s)) (j : ℕ) :
    let L:=lvl (seededBuild P T s) i
    let history:=textChildHistory P T s i j
    history=(labels L.T).take history.length ∧ history.length≤ L.T.length := by
  intro L hist
  have whole:=flat_sequence_prefix (lanes P s T.length i) (T.take j) (T.drop j)
  rw [List.take_append_drop,lanes_model,textCascade_exact P T s hm mn twice i hi] at whole
  have eq:=congrArg (List.filterMap LevelEvent.done?) whole
  simp only [textTrace,trace_completions,List.map_map,Function.comp_def,List.filterMap_append] at eq
  change labels L.T=hist++_ at eq
  constructor
  · rw [eq,List.take_left]
  · have he:=congrArg List.length eq
    simp only [labels,List.length_map,List.length_append] at he
    omega

theorem text_history_next {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (hi : i≤ topIndex (seededBuild P T s)) (j : ℕ) (hj : j< T.length) :
    let fs:=(publicTextPacketState P T s a j).1
    textChildHistory P T s i (j+1)=textChildHistory P T s i j++
      (packetSweep (fs.take i) (some (.raw T[j].val))).2.parent.toList := by
  intro fs
  let init:=lanes P s T.length i
  have lower : fs.take i=rowBankRun Fin.val init (T.take j):=by
    dsimp only [fs]
    rw [row_bank_text_state,row_bank_take,public_text_initial_lanes P T s a hm mn twice,
      take_initial_lanes _ _ _ _ _ hi]
  rw [lower]
  unfold textChildHistory
  rw [List.take_succ_eq_append_getElem hj,flat_sequence_prefix,List.filterMap_append]
  congr 1
  let bank:=rowBankRun Fin.val init (T.take j)
  have h (gs : PatternBank LaneMemory) : flatSequence gs []=[]:=by induction gs <;> simp [flatSequence,events, *]
  change (flatSequence bank (.leaf (.one (.sym T[j].val))::.done (.raw T[j].val)::[])).filterMap _=_
  rw [bank_cut,h,List.append_nil]
  simp [packet_completions,bank]

end ExactPatternStream.ImplementationProof
end

/- Stage.TextRowSource -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch MachineProof

private theorem lemma92TextRowSource_lanes_before {σ : ℕ} (P : List (Fin σ)) (s : Seeds σ P.length) (n i h : ℕ) (hi : i< h) :
    ∃ after,lanes P s n h=lanes P s n i++trainedLane n s i (textLayer (lvl (seededBuild P [] s) i))::after := by
  induction h with
  | zero => omega
  | succ j ih =>
    by_cases here : i=j
    · subst i; exact ⟨[],rfl⟩
    · obtain ⟨rest,split⟩:=ih (by omega)
      refine ⟨rest++[trainedLane n s j (textLayer (lvl (seededBuild P [] s) j))],?_⟩
      simp only [lanes,split,List.append_assoc,List.cons_append]

theorem text_row_source {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (hi : i< topIndex (seededBuild P T s)) (j : ℕ) :
    let L:=lvl (seededBuild P T s) i
    let init:=trainedLane T.length s i (textLayer L)
    let history:=textChildHistory P T s i j
    ((publicTextPacketState P T s a j).1[i]?)=
      some (history.foldl (fun row x=> advanceRow row (some x)) init) := by
  intro L init history
  obtain ⟨tail,cut⟩:=lemma92TextRowSource_lanes_before P s T.length i _ hi
  have same : textLayer (lvl (seededBuild P [] s) i)=textLayer L:=by
    let f (v : FrozenLevel p) : TextLayer:=⟨v.index,v.width,v.count,v.triggerU,v.triggerV⟩
    exact congrArg f (frozen_at P T s a i)
  rw [same] at cut
  obtain ⟨upper,shape⟩:=row_bank_history (T.take j) (lanes P s T.length i) init tail
  have len : (rowBankRun Fin.val (lanes P s T.length i) (T.take j)).length=i:=by
    have hs (q : ℕ) : (lanes P s T.length q).length=q:=by
      induction q with
      | zero => rfl
      | succ k ih => simp [lanes,ih]
    rw [row_run_length,hs]
  rw [row_bank_text_state,public_text_initial_lanes P T s a hm mn twice,cut,shape,
    List.getElem?_append_right len.le,len,Nat.sub_self]
  rfl

theorem text_history_child {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (j : ℕ) (hj : j< T.length) {limit tot : ℕ} {ls rest : PatternBank LaneMemory} (x : Label)
    (run : TextVisit limit (publicTextPacketState P T s a j).1 (.raw T[j].val) ls rest (some x) tot)
    (hi : ls.length≤ topIndex (seededBuild P T s)) :
    let hist:=textChildHistory P T s ls.length j
    let L:=lvl (seededBuild P T s) ls.length
    ∃ live : hist.length< L.T.length,(L.T[hist.length]'live).label=x := by
  intro hist L
  have step:=text_history_next P T s a hm mn twice ls.length hi j hj
  dsimp only at step
  rw [(visited_take_carry run).2] at step
  have h:=text_history_prefix P T s hm mn twice ls.length hi (j+1)
  change _=(labels L.T).take _ ∧ _≤ L.T.length at h
  rw [step] at h
  change hist++[x]=(labels L.T).take (hist++[x]).length ∧ (hist++[x]).length≤ L.T.length at h
  have pos : hist.length< L.T.length:=by simpa using h.2
  have last:=congrArg (fun xs : List Label=> xs[hist.length]?) h.1
  simp [List.getElem?_append_right,labels,List.getElem?_eq_getElem pos] at last
  exact ⟨pos,last.symm⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedCounterGroup -/
section
namespace ExactPatternStream.ImplementationProof
open SoundProof CompletenessProof

private theorem lemma92EmittedCounterGroup_aligned_slice_size {α : Type*} (Z : List α) (g q : ℕ) (hg : 0< g) :
    (slice Z (q*g) ((q+1)*g)).length =
      if q< Z.length/g then g else if q=Z.length/g then Z.length%g else 0 := by
  simp only [slice,List.length_take,List.length_drop,Nat.succ_mul,Nat.add_sub_cancel_left]
  split_ifs with full last
  · have inside := (Nat.le_div_iff_mul_le hg).mp (Nat.succ_le_of_lt full)
    rw [Nat.succ_mul] at inside
    omega
  · subst q
    have eqn := Nat.div_add_mod Z.length g
    rw [Nat.mul_comm g] at eqn
    have rest := Nat.mod_lt Z.length hg
    omega
  · have past : Z.length< q*g := (Nat.div_lt_iff_lt_mul hg).mp (by omega)
    omega

theorem emitted_counter_group_length {F : GroupHash} {L D : Level}
    (h : Adjacent F L D) (σ m q : ℕ) (S : List ParseTree) (A : List Bool)
    (parents : List ParseTree)
    (side : (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T)) :
    let Z := payload S A L.i L.w L.u L.c L.v
    let xs := payloadCounterInputs σ m L S A q
    xs.length=(if q< parents.length then L.c+2 else if q=parents.length then Z.length%(L.c+2) else 0) ∧
      (xs.length=L.c+2 ↔ q< parents.length) := by
  intro Z xs
  have plen : parents.length=Z.length/(L.c+2) := by
    rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · have p := h.next.pat
      change D.P=chunks _ Z (L.c+2) at p
      simp only [p,chunks,List.length_map,List.length_range]
    · have t := h.next.txt
      change D.T=chunks _ Z (L.c+2) at t
      simp only [t,chunks,List.length_map,List.length_range]
  have hlen : xs.length=(if q< Z.length/(L.c+2) then L.c+2
      else if q=Z.length/(L.c+2) then Z.length%(L.c+2) else 0) := by
    change ((slice Z (q*(L.c+2)) ((q+1)*(L.c+2))).map
      (fun a=> cntOf σ m a.2.label)).length=_
    rw [List.length_map]
    exact lemma92EmittedCounterGroup_aligned_slice_size Z (L.c+2) q (by omega)
  simp only [←plen] at hlen
  refine ⟨hlen,?_⟩
  by_cases yes : q< parents.length
  · exact ⟨fun _=> yes,fun _=> by simpa only [if_pos yes] using hlen⟩
  · have short : xs.length< L.c+2 := by
      by_cases last : q=parents.length
      · have eqn : xs.length=Z.length%(L.c+2) := by
          simpa only [if_neg yes,if_pos last] using hlen
        exact eqn ▸ Nat.mod_lt _ (by omega)
      · have eqn : xs.length=0 := by simpa only [if_neg yes,if_neg last] using hlen
        omega
    exact ⟨fun eqn=> False.elim ((Nat.ne_of_lt short) eqn),fun hq=> False.elim (yes hq)⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedParentWord -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof MachineProof SoundProof CompletenessProof DynBrooks

theorem emitted_label_fields {σ m : ℕ} (seed : Seeds σ m) {L D : Level}
    (adj : Adjacent (seededF seed) L D) (S : List ParseTree) (A : List Bool)
    (parents : List ParseTree)
    (side : (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T))
    (q : ℕ) (hit : q< parents.length) :
    let Z := payload S A L.i L.w L.u L.c L.v
    let group := (slice Z (q*(L.c+2)) ((q+1)*(L.c+2))).map (fun pair=> pair.2.label)
    let result := seededF seed L.i L.u L.v L.c group
    (parents[q]).label=.node result.1 result.2.1 result.2.2 := by
  let Z := payload S A L.i L.w L.u L.c L.v
  have eqn : parents=chunks (parentNode (seededF seed) L.i L.u L.v L.c) Z (L.c+2) := by
    rcases side with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact adj.next.pat
    · exact adj.next.txt
  subst parents
  simp only [chunks,List.getElem_map,List.getElem_range,parentNode,ParseTree.label,Z]

end ExactPatternStream.ImplementationProof
end

/- Stage.CounterArrivalIndex -/
section
namespace ExactPatternStream.ImplementationProof
open CompletenessProof

theorem aligned_child_cut {α β : Type*} (f : α→β) (Z : List α) (g r : ℕ)
    (positive : 0< g) (live : r< Z.length) :
    let q := r/g
    let i := r%g
    let xs := (slice Z (q*g) ((q+1)*g)).map f
    i< xs.length ∧ xs.length≤ g ∧ xs[i]?=some (f Z[r]) ∧
      xs=xs.take i++f Z[r]::xs.drop (i+1) := by
  intro q i xs
  have split : q*g+i=r := Nat.div_add_mod' r g
  have limit : i< g := Nat.mod_lt r positive
  have size : xs.length=min g (Z.length-q*g) := by
    simp [xs,slice,Nat.succ_mul]
  have valid : i< xs.length := by rw [size]; omega
  have elt : xs[i]=f Z[r] := by
    simp only [xs,slice,List.getElem_map,List.getElem_take,List.getElem_drop]
    simp only [split]
  refine ⟨valid,by omega,by rw [List.getElem?_eq_getElem valid,elt],?_⟩
  rw [←elt,←List.drop_eq_getElem_cons valid,List.take_append_drop]

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassLaneWork -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

private theorem lemma92TextPassLaneWork_group_state_append {D : Type} (c : ℕ) (init : D) (step : D→Label→D) (finish : D→Label)
    (xs ys : List Label) (r : ℕ) (d : D) :
    let p:=(groupLabels c init step finish r d xs).2
    (groupLabels c init step finish r d (xs++ys)).2=(groupLabels c init step finish p.1 p.2 ys).2 := by
  induction xs generalizing r d with
  | nil => rfl
  | cons x xs ih => cases r <;> apply ih

private theorem lemma92TextPassLaneWork_group_marker_reset {D : Type} (c : ℕ) (init : D) (step : D→Label→D) (finish : D→Label)
    (z : Label) (r : ℕ) (d : D) :
    (groupLabels c init step finish r d (List.replicate (r+1) z)).2=(c+1,init) := by
  induction r generalizing d with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ];exact ih _

private theorem lemma92TextPassLaneWork_group_emission_state {D : Type} (c : ℕ) (init : D) (step : D→Label→D) (finish : D→Label)
    (z x : Label) (hit : Bool) (r : Fin (c+2)) (d : D) :
    let out:=fusedPacket c init step finish z x hit r.val d
    (groupLabels c init step finish r.val d (padEmit c z x hit r).1.1).2=(out.remaining,out.state.1) := by
  cases hit with
  | false =>
    cases h:r.val <;> simp [padEmit,fusedPacket,h,groupLabels]
  | true =>
    cases h:r.val with
    | zero => simp [padEmit,fusedPacket,h,groupLabels]
    | succ n => simpa only [padEmit,if_true,fusedPacket,h,groupLabels] using lemma92TextPassLaneWork_group_marker_reset c init step finish z n (step d x)

theorem lane_state_step {b : ℕ} (u v marker : Label) (c : ℕ) (item : LeafItem)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (q : TriggerState c) (r : Fin (c+2)) (d : Fin b→Bool) (x : Label) :
    let f:=laneStage u v marker c item init step finish (packLane q r.val d)
    let out:=fusedPacket c init step finish marker x (triggerHit u v c q x) r.val d
    f.update f.state x=(packLane (triggerRead u c q x) out.remaining out.state.1,out.padding,out.complete.map Prod.fst) := by
  have dec : (⟨q.1.val%(c+2),Nat.mod_lt _ (by omega)⟩ : Fin (c+2))=q.1 :=
    Fin.ext (Nat.mod_eq_of_lt q.1.isLt)
  have unpack : (fun j : Fin b=>(List.ofFn d).getD j.val false)=d := by
    funext j; simp [List.getD_eq_getElem?_getD,j.isLt]
  simp only [laneStage,packLane,dec,Prod.mk.eta,unpack]

private theorem lemma92TextPassLaneWork_lane_states_group {b : ℕ} (u v marker : Label) (c : ℕ) (item : LeafItem)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (xs : List Label) (q : TriggerState c) (r : Fin (c+2)) (d : Fin b→Bool) :
    let cur:=xs.foldl (padNext u v c) (q,r)
    let padded:=(readPadded u v marker c q r xs).1
    let work:=(groupLabels c init step finish r.val d padded).2.2
    xs.foldl (fun row x=> advanceRow row (some x))
      (laneStage u v marker c item init step finish (packLane q r.val d))=
      laneStage u v marker c item init step finish (packLane cur.1 cur.2.val work) := by
  induction xs generalizing q r d with
  | nil => rfl
  | cons x xs ih =>
    let out:=fusedPacket c init step finish marker x (triggerHit u v c q x) r.val d
    let next:=padNext u v c (q,r) x
    let emitted:=padEmit c marker x (triggerHit u v c q x) r
    have rel : next.2=emitted.2 := by
      cases hit:triggerHit u v c q x <;> simp [next,padNext,emitted,padEmit,hit]
    have count : out.remaining=next.2.val := (fused_countdown ..).trans (congrArg Fin.val rel.symm)
    have update := lane_state_step u v marker c item init step finish q r d x
    let f:=laneStage u v marker c item init step finish (packLane q r.val d)
    have tick : advanceRow f (some x)=laneStage u v marker c item init step finish (packLane next.1 next.2.val out.state.1) := by
      change {f with state:=(f.update f.state x).1}=_
      rw [show f.update f.state x=(packLane (triggerRead u c q x) out.remaining out.state.1,out.padding,out.complete.map Prod.fst) from update,count]
      rfl
    let rem:=(readPadded u v marker c next.1 next.2 xs).1
    have padded : (readPadded u v marker c q r (x::xs)).1=emitted.1.1++rem := by
      dsimp only [readPadded,rem];rw [rel];rfl
    have preState := lemma92TextPassLaneWork_group_emission_state c init step finish marker x (triggerHit u v c q x) r d
    change (groupLabels c init step finish r.val d emitted.1.1).2=(out.remaining,out.state.1) at preState
    simp only [List.foldl_cons]
    rw [tick,ih,padded]
    rw [show (groupLabels c init step finish r.val d (emitted.1.1++rem)).2=
      (groupLabels c init step finish next.2.val out.state.1 rem).2 from
      (lemma92TextPassLaneWork_group_state_append ..).trans (by rw [preState,count])]

theorem lane_work_history {b : ℕ} (u v marker : Label) (c : ℕ) (item : LeafItem) (first : Bool)
    (init : Fin b→Bool) (step : (Fin b→Bool)→Label→(Fin b→Bool)) (finish : (Fin b→Bool)→Label)
    (xs : List Label) :
    let start:=triggerStart c first
    let r:=padResidue c (-1)
    let cur:=xs.foldl (padNext u v c) (start,r)
    let padded:=(readPadded u v marker c start r xs).1
    let active:=slice padded (padded.length/(c+2)*(c+2)) padded.length
    xs.foldl (fun row x=> advanceRow row (some x))
      (laneStage u v marker c item init step finish (packLane start (c+1) init))=
      laneStage u v marker c item init step finish (packLane cur.1 cur.2.val (active.foldl step init)) := by
  intro start r cur padded active
  have result:=lemma92TextPassLaneWork_lane_states_group u v marker c item init step finish xs start r init
  have reset : r.val=c+1:=pad_reset c
  change xs.foldl _ (laneStage _ _ _ _ _ _ _ _ (packLane start r.val init))=
    laneStage _ _ _ _ _ _ _ _ (packLane cur.1 cur.2.val (groupLabels c init step finish r.val init padded).2.2) at result
  rw [reset,groupLabels_exact] at result
  exact result

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassGroupHistory -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem payload_label_list (L : Level) (S : List ParseTree) (A : List Bool) (ne : L.u≠L.v)
    (fresh : Label.marker L.i∉labels S) :
    (payload S A L.i L.w L.u L.c L.v).map (fun a=> a.2.label)=
      (pad (labels S) A L.u L.c L.v (.marker L.i)).1 := by
  have zs := (payload_spec S A L.i L.w L.u L.c L.v ne).2.2
  have ph:=padded_labels S A L.u L.v L.c L.i L.w ne fresh
  rw [←ph,←zs]
  simp [labels,List.map_map,Function.comp_def]

private theorem lemma92TextPassGroupHistory_group_prefix_slice {α : Type} (g pos : ℕ) (hg : 0< g) (whole seen : List α)
    (partialEq : seen=whole.take pos) (size : seen.length=pos) :
    slice seen (pos/g*g) pos=(slice whole (pos/g*g) ((pos/g+1)*g)).take (pos%g) := by
  have eq : pos-pos/g*g=pos%g := (Nat.mod_eq_sub_div_mul ..).symm
  rw [partialEq]
  simp only [slice,List.drop_take,List.take_take,Nat.succ_mul,Nat.add_sub_cancel_left,eq]
  congr 1
  have modlt := Nat.mod_lt pos hg
  omega

theorem packet_group_prefix (L : Level) (S : List ParseTree) (A : List Bool) (ne : L.u≠L.v)
    (fresh : Label.marker L.i∉labels S)
    (follows : ∀ j,1≤ j → j≤(labels S).length → A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (k : ℕ) (hk : k≤(labels S).length) :
    let g:=L.c+2
    let pos:=padRho (labels S) A L.u L.c L.v k
    let cur:=(labels S).take k
    let padded:=(readPadded L.u L.v (.marker L.i) L.c (triggerStart L.c (A.getD 0 false)) (padResidue L.c (-1)) cur).1
    padded.length=pos ∧ slice padded (padded.length/g*g) padded.length=(counterChildLabels L S A (pos/g)).take (pos%g) := by
  intro g pos cur padded
  let all:=labels S
  let init:=triggerStart L.c (A.getD 0 false)
  let r:=padResidue L.c (-1)
  let Z:=payload S A L.i L.w L.u L.c L.v
  let whole:=Z.map (fun a=> a.2.label)
  have size : padded.length=pos:=reader_arrival_position all A L.u L.v (.marker L.i) L.c ne fresh follows k hk
  have complete : (readPadded L.u L.v (.marker L.i) L.c init r all).1=whole :=
    (congrArg Prod.fst (readPadded_of_following all A L.u L.v (.marker L.i) L.c ne follows)).trans
      (payload_label_list L S A ne fresh).symm
  have split := congrArg Prod.fst (readPadded_append L.u L.v (.marker L.i) L.c (all.take k) (all.drop k) init r)
  rw [List.take_append_drop,complete] at split
  change whole=padded++_ at split
  have take : padded=whole.take pos := by rw [split,←size,List.take_left]
  have cut : slice whole ((pos/g)*g) ((pos/g+1)*g)=counterChildLabels L S A (pos/g) := by
    simp [counterChildLabels,slice,whole,Z,g]
  exact ⟨size,by rw [size,lemma92TextPassGroupHistory_group_prefix_slice g pos (by dsimp [g];omega) whole padded take size,cut]⟩

theorem packet_group_parent {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (active : i< topIndex (seededBuild P T s)) :
    let B:=seededBuild P T s
    let L:=lvl B i
    let D:=lvl B (i+1)
    let g:=L.c+2
    let ev:=canonicalParent σ P.length L.i L.c T.length L.u L.v
    let rowSeed:=levelSeed s L.i (g*levelBits σ P.length L.i)
    ∀ (S : List ParseTree) (A : List Bool) (parent : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parent=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parent=D.T) →
      ∀ q, (emitted : q< parent.length) →
      let work:=(counterChildLabels L S A q).foldl ev.step (ev.init rowSeed)
      .node (ev.out work).1 (ev.out work).2.1 (ev.out work).2.2=parent[q].label := by
  intro B L D g ev rowSeed S A parent side q emitted work
  have adj : Adjacent (seededF s) L D:=adjacent (seededF s) (rawStr P) (rawStr T) i active
  have fresh : Label.marker L.i∉labels S := by
    have sh:=reachable_shape (seededF s) (rawStr P) (rawStr T) i active.le
    rcases side with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact sh.1.noMarkers _
    · exact sh.2.noMarkers _
  let Z:=payload S A L.i L.w L.u L.c L.v
  let W:=(pad (labels S) A L.u L.c L.v (.marker L.i)).1
  have zw : Z.map (fun a=> a.2.label)=W := payload_label_list L S A adj.distinct fresh
  have span : parent.length=Z.length/g := by
    rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · have hp:=adj.next.pat
      change D.P=chunks _ Z g at hp
      simp [hp,chunks]
    · have ht:=adj.next.txt
      change D.T=chunks _ Z g at ht
      simp [ht,chunks]
  have qlt : q< W.length/g := by rw [←zw,List.length_map,←span];exact emitted
  have mem : counterChildLabels L S A q∈chunks id W g := by
    apply List.mem_map.mpr
    refine ⟨q,List.mem_range.mpr qlt,?_⟩
    rw [←zw]
    simp [counterChildLabels,slice,Z,g]
  have out:=canonical_chunks P T s hm mn twice i active S A
    (side.imp (fun e=>⟨e.1,e.2.1⟩) (fun e=>⟨e.1,e.2.1⟩)) _ mem
  have label:=emitted_label_fields s adj S A parent side q emitted
  exact (congrArg (fun z : List Bool×(ℕ×ℕ)×Bool=> Label.node z.1 z.2.1 z.2.2) out).trans label.symm

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassCanonicalLane -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem canonical_text_lane {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (live : i< topIndex (seededBuild P T s)) (j : ℕ) :
    let L:=lvl (seededBuild P T s) i
    let hist:=textChildHistory P T s i j
    let pos:=padRho (labels L.T) L.AT L.u L.c L.v hist.length
    let g:=L.c+2
    let q:=hist.foldl (padNext L.u L.v L.c) (triggerStart L.c (decide (i=0)),padResidue L.c (-1))
    let seen:=(counterChildLabels L L.T L.AT (pos/g)).take (pos%g)
    (publicTextPacketState P T s a j).1[i]?=some (unfinishedLane s T.length L q.1 q.2 seen) := by
  intro L hist pos g q seen
  let B:=seededBuild P T s
  let ev:=canonicalParent σ P.length L.i L.c T.length L.u L.v
  let init:=ev.init (levelSeed s L.i (g*levelBits σ P.length L.i))
  let finish work:=let rv:=ev.out work;Label.node rv.1 rv.2.1 rv.2.2
  let data:=(readPadded L.u L.v (.marker L.i) L.c (triggerStart L.c (decide (i=0))) (padResidue L.c (-1)) hist).1
  have before := text_history_prefix P T s hm mn twice i live.le j
  change hist=(labels L.T).take hist.length ∧ hist.length≤ L.T.length at before
  have bound : hist.length≤(labels L.T).length:=by simpa [labels] using before.2
  have ann : L.AT.getD 0 false=decide (i=0) := text_initial_bit (seededF s) (rawStr P) (rawStr T) i live.le
  have part:=packet_group_prefix L L.T L.AT
    (adjacent (seededF s) (rawStr P) (rawStr T) i live).distinct
    ((reachable_shape (seededF s) (rawStr P) (rawStr T) i live.le).2.noMarkers _) (AnnotationProof.level_follows P T s i live.le).2 hist.length bound
  dsimp only at part
  rw [ann,←before.1] at part
  change data.length=pos ∧ slice data (data.length/g*g) data.length=seen at part
  have fold:=lane_work_history L.u L.v (.marker L.i) L.c (.padding L.w) (decide (i=0)) init ev.step finish hist
  dsimp only at fold
  change hist.foldl _ (trainedLane T.length s i (textLayer L))=
    laneStage L.u L.v (.marker L.i) L.c (.padding L.w) init ev.step finish (packLane q.1 q.2.val
      ((slice data (data.length/g*g) data.length).foldl ev.step init)) at fold
  rw [part.2] at fold
  exact (text_row_source P T s a hm mn twice i live j).trans (congrArg some fold)

theorem marker_fold {D : Type} (step : D→Label→D) (z : Label) (r : ℕ) (d : D) :
    addMarkers step z r d=(List.replicate r z).foldl step d := by
  induction r generalizing d with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ];exact ih _

theorem unfinished_lane_update {σ m : ℕ} (s : Seeds σ m) (n : ℕ) (L : Level) (q : TriggerState L.c)
    (r : Fin (L.c+2)) (known : List Label) (x : Label) :
    let e:=canonicalParent σ m L.i L.c n L.u L.v
    let t:=e.init (levelSeed s L.i ((L.c+2)*levelBits σ m L.i))
    let hit:=triggerHit L.u L.v L.c q x
    let complete:=hit || decide (r.val=0)
    let count:=if hit then r.val else 0
    let buf:=known++(x::List.replicate count (.marker L.i))
    let result:=e.out (buf.foldl e.step t)
    let f:=unfinishedLane s n L q r known
    let next:=padNext L.u L.v L.c (q,r) x
    let out:=f.update f.state x
    out.2.1=count ∧ out.2.2=(if complete then some (.node result.1 result.2.1 result.2.2) else none) ∧
      {f with state:=out.1}=unfinishedLane s n L next.1 next.2 (if complete then [] else known++[x]) := by
  intro e t hit complete count buf result f next out
  let finish (work : Fin e.bits→Bool):=let z:=e.out work;Label.node z.1 z.2.1 z.2.2
  let d:=known.foldl e.step t
  let packet:=fusedPacket L.c t e.step finish (.marker L.i) x hit r.val d
  have stepEq:out=(packLane (triggerRead L.u L.c q x) packet.remaining packet.state.1,packet.padding,packet.complete.map Prod.fst) := by
    exact lane_state_step L.u L.v (.marker L.i) L.c (.padding L.w) t e.step finish q r d x
  have rem : packet.remaining=next.2.val := by
    have val:=fused_countdown L.c t e.step finish (.marker L.i) x hit r d
    have same : next.2=(padEmit L.c (.marker L.i) x hit r).2 := by
      cases yes:triggerHit L.u L.v L.c q x <;> simp [hit,next,padNext,padEmit,yes]
    exact val.trans (congrArg Fin.val same.symm)
  rw [stepEq]
  dsimp only [Prod.fst,Prod.snd]
  rw [rem]
  cases hhit:hit with
  | true =>
    simp [count,complete,hhit,packet,fusedPacket,buf,result,marker_fold,List.foldl_append,finish,d,
      unfinishedLane,f,next,padNext,hit,e,t] <;> rfl
  | false =>
    cases hrem:r.val with
    | zero => simp [count,complete,hhit,hrem,packet,fusedPacket,buf,result,List.foldl_append,finish,d,unfinishedLane,f,next,padNext,hit,e,t] <;> rfl
    | succ k => simp [count,complete,hhit,hrem,packet,fusedPacket,buf,result,List.foldl_append,finish,d,unfinishedLane,f,next,padNext,hit,e,t] <;> rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedGroupRow -/
section
namespace ExactPatternStream.MachineProof
open DynBrooks

theorem counted_group_row_sites {Q : Program} (body : ℕ→Program) (e : ℕ)
    (place : ∀ t<(countedGroupRow body e).length,Q[e+t]?=(countedGroupRow body e)[t]?) :
    (∀ t<(body e).length,Q[e+t]?=(body e)[t]?) ∧
    (∀ t<8,Q[e+(body e).length+t]?=(textAccumulateCode (e+(body e).length))[t]?) ∧
    e+(countedGroupRow body e).length=e+(body e).length+8 := by
  have n : (textAccumulateCode (e+(body e).length)).length=8:=rfl
  have len : (countedGroupRow body e).length=(body e).length+8:=by rw [countedGroupRow,List.length_append,n]
  refine ⟨?_,?_,by rw [len,Nat.add_assoc]⟩
  · intro t ht
    rw [place t (by rw [len];omega),countedGroupRow,List.getElem?_append_left ht]
  · intro t ht
    rw [Nat.add_assoc,place _ (by rw [len];omega),countedGroupRow,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]

end ExactPatternStream.MachineProof
end

/- Stage.TextPassGroupSpan -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

private theorem lemma92TextPassGroupSpan_append_slice_group {α : Type} (g : ℕ) (hg : 0< g) (seen add tail : List α)
    (fits : seen.length%g+add.length≤ g) :
    let q:=seen.length/g
    let G:=slice (seen++add++tail) (q*g) ((q+1)*g)
    G.take (seen.length%g+add.length)=G.take (seen.length%g)++add := by
  intro q G
  let partialGroup:=seen.drop (q*g)
  have size : partialGroup.length=seen.length%g:=by
    rw [Nat.mod_eq_sub_div_mul]
    exact List.length_drop
  have ge : q*g≤ seen.length:=Nat.div_mul_le_self _ _
  have eqG : G=(partialGroup++add++tail).take g:=by
    dsimp only [G,slice,partialGroup]
    rw [Nat.succ_mul,Nat.add_sub_cancel_left,List.drop_append_of_le_length
      (show q*g≤(seen++add).length by simp;omega),List.drop_append_of_le_length ge]
  rw [eqG,List.take_take,List.take_take,Nat.min_eq_left fits,Nat.min_eq_left (Nat.mod_lt _ hg).le,←size]
  rw [←List.length_append,List.take_left,List.append_assoc,List.take_left]

theorem canonical_child_span (L : Level) (S : List ParseTree) (A : List Bool) (ne : L.u≠L.v)
    (fresh : Label.marker L.i∉labels S)
    (follows : ∀ j,1≤ j → j≤(labels S).length → A.getD j false=alphaOf ((labels S).getD (j-1) default))
    (k : ℕ) (hk : k< S.length) :
    let U:=labels S
    let α:=U[k]'(by simpa [U,labels] using hk)
    let g:=L.c+2
    let ρ:=padRho U A L.u L.c L.v
    let q:=(U.take k).foldl (padNext L.u L.v L.c) (triggerStart L.c (A.getD 0 false),padResidue L.c (-1))
    let hit:=triggerHit L.u L.v L.c q.1 α
    let r:=ρ k%g
    let count:=if hit then q.2.val else 0
    let packet:=α::List.replicate count (.marker L.i)
    let G:=counterChildLabels L S A (ρ k/g)
    let Z:=payload S A L.i L.w L.u L.c L.v
    ρ (k+1)=ρ k+packet.length ∧ r+packet.length≤ g ∧
    ((hit || decide (q.2.val=0))=true ↔ r+packet.length=g) ∧
    G.take (r+packet.length)=G.take r++packet ∧
    (∀ d, (hd : d< packet.length) → ∃ valid:ρ k+d< Z.length,streamChildLabel Z (ρ k+d) valid=packet[d]) := by
  intro U α g ρ q hit r count pack G Z
  let init:=triggerStart L.c (A.getD 0 false)
  let rem:=padResidue L.c (-1)
  let marker:=Label.marker L.i
  let seen:=(readPadded L.u L.v marker L.c init rem (U.take k)).1
  have hi : k< U.length := by simpa [U,labels] using hk
  have len : seen.length=ρ k := reader_arrival_position U A L.u L.v marker L.c ne fresh follows k hi.le
  have cursor := (reader_canonical_group_cursor U A L.u L.v marker L.c ne fresh follows k hi.le).1
  change r+q.2.val=L.c+1 at cursor
  have span := reader_arrival_span U A L.u L.v marker L.c ne fresh follows k hi
  change ρ (k+1)=ρ k+1+count at span
  have size : pack.length=count+1 := by simp [pack]
  have cap : r+pack.length≤ g := by dsimp only [g];rw [size];dsimp only [count];split <;> omega
  have closed : (hit || decide (q.2.val=0))=true ↔ r+pack.length=g := by
    dsimp only [g]
    rw [size]
    cases h:hit <;> simp only [h,count,Bool.false_eq_true,if_false,Bool.false_or,decide_eq_true_eq,Bool.true_or,if_true,true_iff] <;> omega
  let whole:=Z.map (fun a=> a.2.label)
  have complete : (readPadded L.u L.v marker L.c init rem U).1=whole :=
    (congrArg Prod.fst (readPadded_of_following U A L.u L.v marker L.c ne follows)).trans
      (payload_label_list L S A ne fresh).symm
  have split := congrArg Prod.fst (readPadded_append L.u L.v marker L.c (U.take k) (U.drop k) init rem)
  rw [List.take_append_drop,complete,List.drop_eq_getElem_cons hi] at split
  have cover : ∃ tail,whole=seen++pack++tail := by
    change whole=seen++(readPadded L.u L.v marker L.c q.1 q.2 (α::U.drop (k+1))).1 at split
    refine ⟨(readPadded L.u L.v marker L.c (triggerRead L.u L.c q.1 α)
      (padEmit L.c marker α hit q.2).2 (U.drop (k+1))).1,?_⟩
    cases hh:hit <;> simp only [readPadded,show triggerHit L.u L.v L.c q.1 α=hit from rfl,hh,padEmit,if_true,
      Bool.false_eq_true,if_false] at split <;>
      simpa only [pack,count,hh,padEmit,if_true,Bool.false_eq_true,if_false,List.replicate_zero,List.append_assoc] using split
  obtain ⟨tail,decomp⟩:=cover
  have idx : slice whole (ρ k/g*g) ((ρ k/g+1)*g)=G:=by simp [G,whole,Z,g,slice,counterChildLabels]
  have oldR : seen.length%g=r:=congrArg (·%g) len
  have localCut:=lemma92TextPassGroupSpan_append_slice_group g (by dsimp [g];omega) seen pack tail (oldR ▸ cap)
  dsimp only at localCut
  rw [←decomp,len,idx] at localCut
  refine ⟨by omega,cap,closed,localCut,?_⟩
  intro d hd
  have inZ : ρ k+d< Z.length:=by
    have lenZ := congrArg List.length decomp
    simp only [whole,List.length_map,List.length_append,len] at lenZ;omega
  refine ⟨inZ,?_⟩
  have selected:=congrArg (fun zs : List Label=> zs[ρ k+d]?) decomp
  have v : ρ k+d<(seen++pack).length:=by rw [List.length_append,len];omega
  have lo : seen.length≤ ρ k+d:=by omega
  simpa only [streamChildLabel,whole,List.getElem?_map,List.getElem?_eq_getElem inZ,Option.map_some,List.getElem?_append_left v,
    List.getElem?_append_right lo,len,Nat.add_sub_cancel_left,List.getElem?_eq_getElem hd,Option.some.injEq] using selected

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassChildOutcome -/
section
namespace ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem trained_child_outcome {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (live : i< topIndex (seededBuild P T s)) :
    let B:=seededBuild P T s
    let L:=lvl B i
    let D:=lvl B (i+1)
    let g:=L.c+2
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ k,(hk : k< S.length) →
    let U:=labels S
    let x:=S[k].label
    let pos:=padRho U A L.u L.c L.v k
    let next:=padRho U A L.u L.c L.v (k+1)
    let hist:=U.take k
    let init:=(triggerStart L.c (A.getD 0 false),padResidue L.c (-1))
    let cur:=hist.foldl (padNext L.u L.v L.c) init
    let ready:=(U.take (k+1)).foldl (padNext L.u L.v L.c) init
    let G:=counterChildLabels L S A (pos/g)
    let seen:=G.take (pos%g)
    let nextSeen:=(counterChildLabels L S A (next/g)).take (next%g)
    let f:=unfinishedLane s T.length L cur.1 cur.2 seen
    let out:=f.update f.state x
    let padding:=if triggerHit L.u L.v L.c cur.1 x then cur.2.val else 0
    let groupEnds:=(pos%g+1+padding=g)
    let Z:=payload S A L.i L.w L.u L.c L.v
    out.2.1=padding ∧ out.2.2=(if groupEnds then parents[pos/g]?.map ParseTree.label else none) ∧
      (groupEnds → pos/g< parents.length) ∧
      {f with state:=out.1}=unfinishedLane s T.length L ready.1 ready.2 nextSeen ∧
      next=pos+1+padding ∧ pos%g+1+padding≤ g ∧
      (∀ d, d≤ padding → ∃ good:pos+d< Z.length, streamChildLabel Z (pos+d) good=if d=0 then x else .marker L.i) := by
  intro B L D g S A parents side k hk U x pos nt hist init cur ready G seen nextSeen f out padding endGroup Z
  have adj : Adjacent (seededF s) L D:=adjacent (seededF s) (rawStr P) (rawStr T) i live
  have fresh : Label.marker L.i∉labels S := by
    have both:=reachable_shape (seededF s) (rawStr P) (rawStr T) i live.le
    rcases side with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact both.1.noMarkers _
    · exact both.2.noMarkers _
  have follows : ∀ j,1≤ j → j≤ U.length → A.getD j false=alphaOf (U.getD (j-1) default) := by
    obtain ⟨pat,txt⟩:=AnnotationProof.level_follows P T s i live.le
    rcases side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact pat
    · exact txt
  have ui : k< U.length:=by simpa [U,labels] using hk
  have ux : U[k]=x:=by simp only [U,labels,List.getElem_map,x]
  let trig:=triggerHit L.u L.v L.c cur.1 x
  let finished:=trig || decide (cur.2.val=0)
  let pack:=x::List.replicate padding (.marker L.i)
  have result:=canonical_child_span L S A adj.distinct fresh follows k hk
  dsimp only at result
  change _root_.Eq _ _ ∧ _ at result
  rw [show (labels S)[k]'(by simpa [labels] using hk)=x from ux] at result
  change nt=pos+pack.length ∧ pos%g+pack.length≤ g ∧ (finished=true ↔ pos%g+pack.length=g) ∧
    G.take (pos%g+pack.length)=seen++pack ∧ ∀ d,(hd:d< pack.length) → ∃ good:pos+d< Z.length,streamChildLabel Z (pos+d) good=pack[d] at result
  obtain ⟨span,cap,cl,batch,words⟩:=result
  have number : pack.length=padding+1 := by simp [pack]
  have gp : 0< g:=by dsimp [g];omega
  let ix:=pos%g
  have head : 0< pack.length:=by omega
  obtain ⟨first,_⟩:=words 0 head
  rw [Nat.add_zero] at first
  obtain ⟨present,gl,_,_⟩:=aligned_child_cut (fun z : Bool×ParseTree=> z.2.label) Z g pos gp first
  change ix< G.length at present
  change G.length≤ g at gl
  have cnt:=unfinished_lane_update s T.length L cur.1 cur.2 seen x
  dsimp only at cnt
  let ev:=canonicalParent σ P.length L.i L.c T.length L.u L.v
  let start:=ev.init (levelSeed s L.i (g*levelBits σ P.length L.i))
  let digest:=ev.out ((seen++pack).foldl ev.step start)
  let label:=Label.node digest.1 digest.2.1 digest.2.2
  have now : ready=padNext L.u L.v L.c cur x:=by
    dsimp only [ready]
    rw [List.take_succ_eq_append_getElem ui,List.foldl_append,ux]
    rfl
  change out.2.1=padding ∧ out.2.2=(if finished then some label else none) ∧
    {f with state:=out.1}=unfinishedLane s T.length L (padNext L.u L.v L.c cur x).1
       (padNext L.u L.v L.c cur x).2 (if finished then [] else seen++[x]) at cnt
  have finishedEq : finished=true ↔ endGroup:=by
    change finished=true ↔ pos%g+1+padding=g
    rw [cl,number]
    omega
  have cut (yes : endGroup) : pos%g+pack.length=g := cl.mp (finishedEq.mpr yes)
  have glen (yes : endGroup) : G.length=g := by
    have b:=congrArg List.length batch
    rw [cut yes] at b
    have seenLen : seen.length=ix := List.length_take_of_le present.le
    simp only [List.length_take,List.length_append,Nat.min_eq_right gl] at b
    rw [seenLen] at b
    exact b.trans (cut yes)
  have emitted (yes : endGroup) : pos/g< parents.length:=by
    apply (emitted_counter_group_length adj σ P.length (pos/g) S A parents side).2.mp
    simpa only [G,counterChildLabels,payloadCounterInputs,List.length_map] using glen yes
  have nextEq : nt=pos+1+padding:=by omega
  have within : pos%g+1+padding≤ g:=by omega
  have orig : g*(pos/g)+ix=pos := Nat.div_add_mod .. 
  have after : nt=g*(pos/g)+(ix+pack.length):=by omega
  refine ⟨cnt.1,?_,emitted,?_,nextEq,within,?_⟩
  · rw [cnt.2.1]
    by_cases yes:endGroup
    · rw [if_pos yes,if_pos (finishedEq.mpr yes),List.getElem?_eq_getElem (emitted yes),Option.map_some]
      have allG : seen++pack=G := by rw [←batch,cut yes,List.take_of_length_le gl]
      dsimp only [label,digest]
      rw [allG]
      exact congrArg some (packet_group_parent P T s hm mn twice i live S A parents side (pos/g) (emitted yes))
    · rw [if_neg yes,if_neg (fun v=> yes (finishedEq.mp v))]
  · rw [cnt.2.2,←now]
    by_cases yes:endGroup
    · have full : ix+pack.length=g:=cut yes
      have modZero : nt%g=0:=by rw [after,full,Nat.mul_add_mod_self_left,Nat.mod_self]
      simp [finishedEq.mpr yes,nextSeen,modZero]
    · have notTrig : trig=false:=by
        cases ht:trig with
        | true => exact False.elim (yes (finishedEq.mp (by simp [finished,ht])))
        | false => rfl
      have noPad : padding=0:=by change (if trig then _ else _)=_;rw [notTrig];rfl
      have short : ix+pack.length< g:=lt_of_le_of_ne cap (fun h=> yes (finishedEq.mp (cl.mpr h)))
      have divSame : nt/g=pos/g:=by rw [after,Nat.mul_add_div gp,Nat.div_eq_of_lt short,Nat.add_zero]
      have modSame : nt%g=ix+pack.length:=by rw [after,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt short]
      have nextList : nextSeen=seen++[x]:=by
        change (counterChildLabels L S A (nt/g)).take (nt%g)=_
        rw [divSame,modSame,batch]
        simp [pack,noPad]
      rw [if_neg (fun v=> yes (finishedEq.mp v)),nextList]
  · intro d hd
    obtain ⟨good,val⟩:=words d (by omega)
    refine ⟨good,val.trans ?_⟩
    cases d with
    | zero => rfl
    | succ l => simp [pack,List.getElem_replicate]

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassPhysicalChild -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch

theorem public_ordinal_payload {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (hi : i≤ topIndex (seededBuild P T seed)) (j : ℕ) (f : FlatStage LeafItem LaneMemory) :
    let B:=seededBuild P T seed
    let L:=lvl B i
    let k:=(textChildHistory P T seed i j).length
    countedTextMeaning P T seed w j i f=ordinalPayload seed w T.length (promotionHeapBase w σ P.length)
      (trainedPayloadStart σ P.length T.length B i) L L.T L.AT k := by
  intro B L k
  have before:=(text_history_prefix P T seed hm mn twice i hi j).1
  have ann : L.AT.getD 0 false=decide (i=0):=text_initial_bit (seededF seed) (rawStr P) (rawStr T) i hi
  have co : (textChildHistory P T seed i j).foldl (padNext L.u L.v L.c)
      (triggerStart L.c (decide (i=0)),padResidue L.c (-1))=countedCursor L L.T L.AT k := by
    unfold countedCursor
    rw [ann]
    exact congrArg (fun xs=> xs.foldl (padNext L.u L.v L.c) (triggerStart L.c (decide (i=0)),padResidue L.c (-1))) before
  exact congrArg (fun z : TriggerState L.c×Fin (L.c+2) => GroupPayloadMeaning seed w T.length
    (promotionHeapBase w σ P.length) (trainedPayloadStart σ P.length T.length B i) L z.1 z.2
    (countedPending L L.T L.AT k)) co

theorem ordinal_kernel_result {σ w : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (live : i< topIndex (seededBuild P T seed))
    (Q : Program) (ω : ℕ→BitVec w) (base start first last : ℕ) (arena : Finset ℕ) :
    let B:=seededBuild P T seed
    let L:=lvl B i
    let D:=lvl B (i+1)
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      (S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T) →
    ∀ k,(hk : k< S.length) → GroupChildKernelAt seed Q ω T.length base i start first last L S A parents k hk arena →
    let meaning : TextRowMeaning LaneMemory:=fun _ _ => ordinalPayload seed w T.length base start L S A (k+1)
    let dt:=Nat.clog 2 (L.c+2)
    let bank:=start+2*countHashBits σ P.length i L.c+2*levelBits σ P.length i+(3*dt+1)
    let x:=S[k].label
    ∀ (a : Config w) (bytes : List Bool),a.pc=first → bytes.length=countPayloadBits σ P.length T.length i L.c →
      ordinalPayload seed w T.length base start L S A k bytes → HeaderImage a base start bytes →
      Coded σ P.length i x → TextParsedRow σ P.length i L.c base start (packedLabelWord w σ P.length i x) a.mem →
      PadParameters w (kCnt σ P.length) base bank (slotBits (kCnt σ P.length) T.length) dt a → (a.mem 33).toNat=L.c+2 →
      ∃ d,Reach Q ω a d ∧ d.pc=last ∧ TextChildRecordResult σ P.length T.length base i L.c meaning
        (ordinalLane seed T.length L S A k) x start arena a d := by
  intro B L D S A parents side k hk kernel after dt bank x a data ap sz old img coded parsed params arity
  let f:=ordinalLane seed T.length L S A k
  let par:=keptParent L S A parents k x
  let pos:=countedOrdinal L S A k
  have out:=trained_child_outcome P T seed hm mn twice i live S A parents side k hk
  have pad : (f.update f.state x).2.1=ordinalPadding L S A k x := out.1
  have sent : (f.update f.state x).2.2=par:=out.2.1
  obtain ⟨d,path,pc,bits,padWord,flag,result,cons,frame⟩:=kernel a data ap sz old img coded parsed params arity
  refine ⟨d,path,pc,⟨bits,padWord.trans pad.symm,flag.trans (congrArg (fun v=> MachineProof.bitWord w (Option.isSome v)) sent.symm),?_,cons,frame⟩⟩
  intro y hy
  have yes : par=some y := sent.symm.trans hy
  obtain ⟨value,bit⟩:=result _ yes
  have node : y∈labels parents := by
    change (if pos%L.g+1+ordinalPadding L S A k x=L.g then parents[pos/L.g]?.map ParseTree.label else none)=some y at yes
    split at yes
    · obtain ⟨tree,selected,vy⟩:=Option.map_eq_some_iff.mp yes
      exact List.mem_map.mpr ⟨tree,List.mem_of_getElem? selected,vy⟩
    · contradiction
  have legal:=levels_coded P T seed hm (i+1) live
  obtain ⟨tree,contained,vy⟩:=List.mem_map.mp node
  rw [←vy]
  rcases side with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · exact ⟨vy ▸ value,vy ▸ bit,legal.1 _ contained⟩
  · exact ⟨vy ▸ value,vy ▸ bit,legal.2 _ contained⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.TextPassVisitKernel -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

theorem public_ordinal_lane {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (i : ℕ) (live : i< topIndex (seededBuild P T s)) (j : ℕ) :
    let L:=lvl (seededBuild P T s) i
    let k:=(textChildHistory P T s i j).length
    (publicTextPacketState P T s a j).1[i]?=some (ordinalLane s T.length L L.T L.AT k) := by
  intro L k
  have hist:=(text_history_prefix P T s hm mn twice i live.le j).1
  have ann : L.AT.getD 0 false=decide (i=0):=text_initial_bit (seededF s) (rawStr P) (rawStr T) i live.le
  have co : (textChildHistory P T s i j).foldl (padNext L.u L.v L.c)
      (triggerStart L.c (decide (i=0)),padResidue L.c (-1))=countedCursor L L.T L.AT k := by
    unfold countedCursor
    rw [ann]
    exact congrArg (fun xs=> xs.foldl (padNext L.u L.v L.c) (triggerStart L.c (decide (i=0)),padResidue L.c (-1))) hist
  exact (canonical_text_lane P T s a hm mn twice i live j).trans
    (congrArg (fun c : TriggerState L.c×Fin (L.c+2)=> some (unfinishedLane s T.length L c.1 c.2
      (countedPending L L.T L.AT k))) co)

theorem text_group_visit {σ w p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length)
    (Q : Program) (ω : Tape w) (body : ℕ→Program) (e : ℕ)
    (place : ∀ t<(countedGroupRow body e).length,Q[e+t]?=(countedGroupRow body e)[t]?)
    (limit : ℕ) (signed : 2*limit<2^w) (large : 4*T.length<2^w) :
    let B:=seededBuild P T s
    let h:=topIndex B
    let base:=promotionHeapBase w σ P.length
    let arena:=trainedParentArena w σ P.length T.length B h
    let meaning:=countedTextMeaning P T s w
    (∀ i,(live : i< h) → let L:=lvl B i
      ∀ k (valid : k< L.T.length),
      GroupChildKernelAt s Q ω T.length base i (trainedPayloadStart σ P.length T.length B i) e
        (e+(body e).length) L L.T L.AT (lvl B (i+1)).T k valid arena) →
    ∀ j (hj : j< T.length) ls f rest x tot,
      let mix:=mixedTextMeaning (meaning j) (meaning (j+1))
      TextVisit limit (publicTextPacketState P T s a j).1 (.raw T[j].val) ls (f::rest) (some x) tot →
      TextRowEvaluatorBetween Q ω σ P.length T.length base h limit e (e+(countedGroupRow body e).length)
        (trainedCounts B) (fun i=>(lvl B i).w)
        (TextPackedRows σ P.length T.length base h (trainedCounts B) (fun i=>(lvl B i).w) (mix ls.length))
        (TextPackedRows σ P.length T.length base h (trainedCounts B) (fun i=>(lvl B i).w) (mix (ls.length+1)))
        arena ls f rest x tot := by
  intro B h base arena meaning kernels j hj ls f rest x tot mix visit
  let i:=ls.length
  let L:=lvl B i
  let k:=(textChildHistory P T s i j).length
  have height : (publicTextPacketState P T s a j).1.length=h:=by
    rw [row_bank_text_state,row_run_length,public_text_initial_lanes P T s a hm mn twice]
    dsimp only [h]
    induction topIndex B with
    | zero => rfl
    | succ n ih => simp [lanes,ih]
  obtain ⟨old,cut,sz,carry⟩:=visited_carry visit
  have live : i< h:=by rw [cut,List.length_append,List.length_cons,sz] at height;dsimp [i];omega
  have atRow : (publicTextPacketState P T s a j).1[i]?=some f:=by
    rw [cut,show i=old.length from sz.symm];exact text_row_at old f rest
  have stage : f=ordinalLane s T.length L L.T L.AT k :=
    Option.some.inj (atRow.symm.trans (public_ordinal_lane P T s a hm mn twice i live j))
  obtain ⟨hk,actual⟩:=text_history_child P T s a hm mn twice j hj x visit live.le
  change k< L.T.length at hk
  change L.T[k].label=x at actual
  have afterLen : (textChildHistory P T s i (j+1)).length=k+1:=by
    rw [text_history_next P T s a hm mn twice i live.le j hj,(visited_take_carry visit).2]
    simp [k]
  have init (buf : List Bool) (rel : mix i i f buf) :
      ordinalPayload s w T.length base (trainedPayloadStart σ P.length T.length B i) L L.T L.AT k buf := by
    have r : meaning j i f buf:=by simpa only [mix,mixedTextMeaning,lt_irrefl,if_false] using rel
    rw [←public_ordinal_payload P T s hm mn twice i live.le j f]
    exact r
  have later (g : FlatStage LeafItem LaneMemory) (buf : List Bool)
      (rel : ordinalPayload s w T.length base (trainedPayloadStart σ P.length T.length B i) L L.T L.AT (k+1) buf) :
      mix (i+1) i g buf:=by
    simp only [mix,mixedTextMeaning,Nat.lt_succ_self,if_true,meaning,public_ordinal_payload P T s hm mn twice i live.le (j+1) g,afterLen]
    exact rel
  have out:=trained_child_outcome P T s hm mn twice i live L.T L.AT (lvl B (i+1)).T (Or.inr ⟨rfl,rfl,rfl⟩) k hk
  have pad : (f.update f.state x).2.1=ordinalPadding L L.T L.AT k x:=by rw [stage,←actual];exact out.1
  have small : L.c≤ P.length := by
    have span := (adjacent (seededF s) (rawStr P) (rawStr T) i live).span
    change L.c+2≤ L.P.length at span
    have dims : L.P.length≤ P.length+1:=by simpa only [L,B,seededBuild,rawStr,List.length_map] using
      (dimensions (seededF s) (rawStr P) (rawStr T) i live.le).2.2
    omega
  have padSigned : 2*(f.update f.state x).2.1<2^w:=by
    rw [pad];simp only [ordinalPadding]
    have rem:=(countedCursor L L.T L.AT k).2.isLt
    split <;> omega
  have wide : 0< L.w:=by
    rw [show L.w=∏ j∈Finset.range i,(lvl B j).g from trained_width_product P T s i live.le]
    exact Finset.prod_pos fun j _=> by simp [Level.g]
  have arenaLow : Finset.range 512⊆arena:=Finset.subset_union_left.trans Finset.subset_union_left
  have safe : 512≤ base:=(Nat.le_add_right 512 _).trans (Nat.le_succ _)
  obtain ⟨_,add,ends⟩:=counted_group_row_sites body e place
  rw [ends]
  apply packed_child_to_next_row ω _ _ _ _ arena ((Finset.range_mono (by decide)).trans arenaLow)
    ((by decide : 234≤512).trans safe) ls f rest
    (fun l neq g buf prior=> by
      have hh : mix i l=mix (i+1) l:=mixed_text_other (meaning j) (meaning (j+1)) i l neq
      exact (congrArg (fun v=> v g buf) hh).mp prior)
    x tot wide signed padSigned add
  intro d buf pc len now image coded parser params arity
  have next:=ordinal_kernel_result P T s hm mn twice i live Q ω base (trainedPayloadStart σ P.length T.length B i)
    e (e+(body e).length) arena L.T L.AT (lvl B (i+1)).T (Or.inr ⟨rfl,rfl,rfl⟩) k hk (kernels i live k hk)
  obtain ⟨z,path,last,res⟩:=next d buf pc len (init buf now) image (actual.symm ▸ coded) (actual.symm ▸ parser) params arity
  rw [←stage,actual] at res
  obtain ⟨bytes,bytesLen,rel,contents,ext⟩:=res.record
  exact ⟨z,path,last,⟨⟨bytes,bytesLen,later _ bytes rel,contents,ext⟩,res.padding,res.parent,res.label,res.constants,res.frame⟩⟩

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport GroupReader Dispatch

theorem solution {σ w p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length)
    (Q : Program) (ω : Tape w) (body : ℕ→Program) (e : ℕ)
    (place : ∀ t<(countedGroupRow body e).length,Q[e+t]?=(countedGroupRow body e)[t]?)
    (limit : ℕ) (signed : 2*limit<2^w) (large : 4*T.length<2^w) :
    let B:=seededBuild P T s
    let h:=topIndex B
    let base:=promotionHeapBase w σ P.length
    let arena:=trainedParentArena w σ P.length T.length B h
    let meaning:=countedTextMeaning P T s w
    (∀ i,(live : i< h) → let L:=lvl B i
      ∀ k (valid : k< L.T.length),
      GroupChildKernelAt s Q ω T.length base i (trainedPayloadStart σ P.length T.length B i) e
        (e+(body e).length) L L.T L.AT (lvl B (i+1)).T k valid arena) →
    ∀ j (hj : j< T.length) ls f rest x tot,
      let mix:=mixedTextMeaning (meaning j) (meaning (j+1))
      TextVisit limit (publicTextPacketState P T s a j).1 (.raw T[j].val) ls (f::rest) (some x) tot →
      TextRowEvaluatorBetween Q ω σ P.length T.length base h limit e (e+(countedGroupRow body e).length)
        (trainedCounts B) (fun i=>(lvl B i).w)
        (TextPackedRows σ P.length T.length base h (trainedCounts B) (fun i=>(lvl B i).w) (mix ls.length))
        (TextPackedRows σ P.length T.length base h (trainedCounts B) (fun i=>(lvl B i).w) (mix (ls.length+1)))
        arena ls f rest x tot :=
  @ExactPatternStream.ImplementationProof.text_group_visit σ w p P T s a hm mn twice hn Q ω body e place limit signed large
