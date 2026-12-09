-- Prove2me | solution 1 for DynApproxIdx.Main.materialize_phase_edit_log
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:27:35.041058+00:00
-- url     : https://prove2.me/submissions/fb262d90-74bd-4622-ac68-bfa8eb601e49

import Definitions.hex_6e.hex_55.Def_DynApproxIdx_Main_SnapshotMerge

open DynApproxIdx.Main TextScan

private theorem mergeSize (f g : List TextScan) :
    (countedMerge f g).1 ≤ f.length+g.length ∧ (countedMerge f g).2.length ≤ (countedMerge f g).1 ∧
    consumed (countedMerge f g).2 ≤ consumed f := by
  induction f,g using countedMerge.induct with
  | case1 => simp [countedMerge,consumed]
  | case2 fs x gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    simp_all [consumed]
    omega
  | case3 b n gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    simp_all [consumed]
    omega
  | case4 n fs b m gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    simp_all [consumed]
    omega
  | case5 x fs b gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    simp_all [consumed]
    omega
  | case6 x fs b m gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    cases b <;> simp_all [consumed] <;> omega
  | case7 n fs b m gs hm t out he ih =>
    rw [he] at ih
    rw [countedMerge,if_pos hm,he]
    simp_all [consumed]
    omega
  | case8 n fs b m gs hm t out he ih =>
    rw [he] at ih
    rw [countedMerge,if_neg hm,he]
    simp_all [consumed]
    omega

private theorem largePrefix (b : Bool) (m : ℕ) (g : List TextScan) (A B : List ℕ)
    (h : A.length ≤ m) :
    run (.use b m::g) (A++B) = (if b then A else []) ++ run (.use b (m-A.length)::g) B := by
  cases b <;> simp [run,List.take_append,List.drop_append,List.take_of_length_le h,List.drop_eq_nil_of_le h,List.append_assoc]

private theorem mergeRuns (f g : List TextScan) : ∀ T : List ℕ, consumed f ≤ T.length →
    run (countedMerge f g).2 T = run g (run f T) := by
  induction f,g using countedMerge.induct with
  | case1 => simp [countedMerge,run]
  | case2 fs x gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    intro T h
    simpa [run] using congrArg (List.cons x) (ih T h)
  | case3 b n gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    intro T h
    cases b <;> simpa [run] using ih T h
  | case4 n fs b m gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    intro T h
    simp only [consumed] at h
    exact ih (T.drop n) (by simp only [List.length_drop]; omega)
  | case5 x fs b gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    intro T h
    cases b <;> simpa [run] using ih T h
  | case6 x fs b m gs t out he ih =>
    rw [he] at ih
    rw [countedMerge,he]
    intro T h
    cases b
    · simpa [run] using ih T h
    · simpa [run] using congrArg (List.cons x) (ih T h)
  | case7 n fs b m gs hm t out he ih =>
    rw [he] at ih
    rw [countedMerge,if_pos hm,he]
    intro T h
    simp only [consumed] at h
    have hn : n ≤ T.length := by omega
    have hl : (T.take n).length = n := by simp [Nat.min_eq_left hn]
    rw [show run (.use true n::fs) T = T.take n ++ run fs (T.drop n) by rfl,largePrefix b m gs _ _ (by simpa [hl] using hm),hl]
    have hrun := ih (T.drop n) (by simp only [List.length_drop]; omega)
    cases b <;> simp_all [run]
  | case8 n fs b m gs hm t out he ih =>
    rw [he] at ih
    rw [countedMerge,if_neg hm,he]
    intro T h
    simp only [consumed] at h
    have hn : n ≤ T.length := by omega
    have hl : m ≤ (T.take n).length := by simp only [List.length_take]; omega
    have hmn : min m n = m := Nat.min_eq_left (by omega)
    have hlen : consumed (.use true (n-m)::fs) ≤ (T.drop m).length := by
      simp only [consumed,List.length_drop]; omega
    have hdrop : m+(n-m)=n := by omega
    have hrun := ih (T.drop m) hlen
    cases b <;> simp_all [run,List.drop_append_of_le_length hl,List.take_append_of_le_length hl,
      List.drop_take,List.drop_drop,List.take_take]

private theorem opSound (T : List ℕ) (o : Op) :
    (ofOp T.length o).length ≤ 3 ∧ consumed (ofOp T.length o) ≤ T.length ∧
    nextLength T.length o = (o.apply T).length ∧ run (ofOp T.length o) T = o.apply T := by
  cases o with
  | qry q pat => simp [ofOp, consumed, nextLength, run, Op.apply]
  | ins p x =>
    let i := min p T.length
    have hi : i ≤ T.length := Nat.min_le_right _ _
    have rest : (T.drop i).take (T.length-i) = T.drop i := by
      exact List.take_of_length_le (by simp)
    have htake : T.take i = T.take p := List.take_eq_take_min.symm
    have hdrop : T.drop i = T.drop p := by
      by_cases h : p≤T.length
      · simp [i,Nat.min_eq_left h]
      · simp [i,Nat.min_eq_right (by omega : T.length≤p),List.drop_eq_nil_of_le (by omega : T.length≤p)]
    change _ ∧ consumed [.use true i,.emit x,.use true (T.length-i)] ≤ _ ∧ _ ∧
      run [.use true i,.emit x,.use true (T.length-i)] T = _
    simp [ofOp,consumed,nextLength,run,Op.apply,htake,hdrop,List.length_take,List.length_drop]
    omega
  | del p =>
    by_cases h : p<T.length
    · have hrest : (T.drop (p+1)).take (T.length-p-1) = T.drop (p+1) := by
        apply List.take_of_length_le
        simp only [List.length_drop]; omega
      simp [ofOp,h,consumed,nextLength,run,Op.apply,
        List.eraseIdx_eq_take_drop_succ,List.drop_drop,hrest]
      omega
    · have he := List.eraseIdx_of_length_le (l:=T) (k:=p) (by omega)
      simp [ofOp,h,consumed,nextLength,run,Op.apply,he]

private def Safe (T : List ℕ) : List (List TextScan) → Prop
  | [] => True
  | f::fs => consumed f ≤ T.length ∧ Safe (run f T) fs

private def allScans (T : List ℕ) : List (List TextScan) → List ℕ
  | [] => T
  | f::fs => allScans (run f T) fs

private theorem phaseStart (T : List ℕ) (ops : List Op) :
    let fs := editPlans T.length ops
    fs.length = ops.length ∧ volume fs ≤ 3*ops.length ∧
    Safe T fs ∧ allScans T fs = ops.foldl (fun t o => o.apply t) T := by
  induction ops generalizing T with
  | nil => simp [editPlans,volume,Safe,allScans]
  | cons o ops ih =>
    obtain ⟨hl,hd,hn,hr⟩ := opSound T o
    obtain ⟨hn',hv,hs,hh⟩ := ih (o.apply T)
    simp only [editPlans,hn,List.length_cons,hn',Safe,allScans,hr,List.foldl_cons]
    refine ⟨trivial,?_,⟨hd,hs⟩,hh⟩
    change (ofOp T.length o).length + volume (editPlans (o.apply T).length ops) ≤ _
    omega

private theorem levelNumbers (fs : List (List TextScan)) :
    volume (mergePairs fs) ≤ volume fs ∧ levelCost fs ≤ volume fs ∧
    (mergePairs fs).length = (fs.length+1)/2 := by
  induction fs using mergePairs.induct with
  | case1 => simp [volume,mergePairs,levelCost]
  | case2 => simp [volume,mergePairs,levelCost]
  | case3 f g rest ih =>
    obtain ⟨hc,hl,_⟩ := mergeSize f g
    simp only [mergePairs,levelCost,List.length_cons]
    change (countedMerge f g).2.length + volume (mergePairs rest) ≤ f.length+ (g.length+volume rest) ∧
      (countedMerge f g).1 + levelCost rest ≤ f.length + (g.length+volume rest) ∧ _
    omega

private theorem levelSound (fs : List (List TextScan)) (T : List ℕ) (h : Safe T fs) :
    Safe T (mergePairs fs) ∧ allScans T (mergePairs fs) = allScans T fs := by
  induction fs using mergePairs.induct generalizing T with
  | case1 => exact ⟨h,rfl⟩
  | case2 => exact ⟨h,rfl⟩
  | case3 f g rest ih =>
    obtain ⟨hf,hg,hs⟩ := h
    obtain ⟨hs',hh⟩ := ih (run g (run f T)) hs
    have hr : run (merge f g) T = run g (run f T) := mergeRuns f g T hf
    exact ⟨⟨(mergeSize f g).2.2.trans hf,hr.symm ▸ hs'⟩,by simpa only [mergePairs,allScans,hr] using hh⟩

private theorem passes (d : ℕ) (fs : List (List TextScan)) :
    volume (levels d fs) ≤ volume fs ∧ totalCost d fs ≤ volume fs*d ∧
    (fs.length ≤ 2^d → (levels d fs).length ≤ 1) ∧
    ∀ T, Safe T fs → Safe T (levels d fs) ∧ allScans T (levels d fs) = allScans T fs := by
  induction d generalizing fs with
  | zero => simp [levels,totalCost]
  | succ d ih =>
    obtain ⟨hv,hc,hcount⟩ := levelNumbers fs
    obtain ⟨hV,hC,hCount,hS⟩ := ih (mergePairs fs)
    refine ⟨hV.trans hv,?_,?_,?_⟩
    · change levelCost fs + totalCost d (mergePairs fs) ≤ _
      have hcm := hC.trans (Nat.mul_le_mul_right d hv)
      rw [Nat.mul_succ]; omega
    · intro h
      apply hCount
      rw [hcount,Nat.pow_succ] at *
      omega
    · intro T h
      obtain ⟨h1,h2⟩ := levelSound fs T h
      obtain ⟨s1,s2⟩ := hS T h1
      exact ⟨s1,s2.trans h2⟩

theorem solution (T : List ℕ) (ops : List Op) :
    let fs := TextScan.editPlans T.length ops
    let d := Nat.clog 2 ops.length
    TextScan.materialize T ops = ops.foldl (fun t o => o.apply t) T ∧
    (TextScan.levels d fs).length ≤ 1 ∧
    (∀ i, TextScan.volume (TextScan.levels i fs) ≤ 3*ops.length) ∧
    TextScan.totalCost d fs ≤ 3*ops.length*d ∧
    ∀ f ∈ TextScan.levels d fs, TextScan.consumed f ≤ T.length := by
  let fs := editPlans T.length ops
  let d := Nat.clog 2 ops.length
  obtain ⟨hlen,hv,hs,hr⟩ := phaseStart T ops
  obtain ⟨_,hc,hn,hp⟩ := passes d fs
  have bound : fs.length ≤ 2^d := hlen ▸ (Nat.le_pow_clog (by decide : 1<2) ops.length)
  have short := hn bound
  obtain ⟨hfinal,hresult⟩ := hp T hs
  have eqend : allScans T (levels d fs) = ops.foldl (fun t o => o.apply t) T := hresult.trans hr
  refine ⟨?_,short,fun i => (passes i fs).1.trans hv,hc.trans (Nat.mul_le_mul_right _ hv),?_⟩
  · unfold materialize
    change (match levels d fs with | [] => T | f::_ => run f T) = _
    rw [← eqend]
    cases he : levels d fs with
    | nil => rfl
    | cons f tail =>
      have ht : tail=[] := by rw [he] at short; simpa using short
      subst tail; rfl
  · intro f hf
    change f ∈ levels d fs at hf
    cases he : levels d fs with
    | nil => simp [he] at hf
    | cons g tail =>
      have ht : tail=[] := by rw [he] at short; simpa using short
      subst tail
      have hfg : f=g := by simpa [he] using hf
      subst f
      rw [he] at hfinal
      exact hfinal.1
