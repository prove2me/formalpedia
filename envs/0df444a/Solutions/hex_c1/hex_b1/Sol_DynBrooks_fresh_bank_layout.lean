-- Prove2me | solution 1 for DynBrooks.fresh_bank_layout
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:24:47.126211+00:00
-- url     : https://prove2.me/submissions/517f7fd0-b6b1-4700-8ace-fa9161ef9181

import Definitions.hex_52.hex_2a.Def_DynBrooks_FreshBankLayout

open DynBrooks

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem identifies {pages : List ℕ} {row f q b k : ℕ} (nd : pages.Nodup) (pos : 0 < row)
    (fq : f%4 < 2) (look : pages[row-1]?=some q) (odd : q%2=1) (found : directorySlot k∈pages) :
    (f/4,2*(q/2)+f%4)=(b,k) ↔ row=pages.idxOf (directorySlot k)+1 ∧ f=4*b+k%2 := by
  have sk := slot_odd k
  have sh := slot_half k
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp look
  have idx : pages.idxOf q=row-1 := by simpa only [← eq] using nd.idxOf_getElem (row-1) valid
  constructor
  · intro h
    have be := congrArg Prod.fst h
    have ke := congrArg Prod.snd h
    change f/4=b at be
    change 2*(q/2)+f%4=k at ke
    have qm : q=directorySlot k := by omega
    rw [qm] at idx
    exact ⟨by omega,by omega⟩
  · rintro ⟨reg,lane⟩
    have r : row-1=pages.idxOf (directorySlot k) := by omega
    rw [r,List.getElem?_idxOf found] at look
    have qm : directorySlot k=q := Option.some.inj look
    apply Prod.ext <;> dsimp only <;> omega

private theorem other_cell {w} (cells : (ℕ × ℕ) →₀ BitVec w) (target k bank q : ℕ) (v : BitVec w)
    (odd : q%2=1) (other : bank≠target ∨ q≠directorySlot k) :
    bankPageMinimum (cells.update (target,k) v) bank q=bankPageMinimum cells bank q := by
  have so := slot_odd k
  have sh := slot_half k
  have neq (p : ℕ) (hp : p<2) : (bank,2*(q/2)+p) ≠ (target,k) := by
    intro eq
    have bh := congrArg Prod.fst eq
    have kh := congrArg Prod.snd eq
    change bank=target at bh
    change 2*(q/2)+p=k at kh
    rcases other with out|out
    · exact out bh
    · apply out; omega
  have a : (bank,2*(q/2)) ≠ (target,k) := by simpa using neq 0 (by decide)
  have b := neq 1 (by decide)
  simp only [bankPageMinimum,Finsupp.update_apply,if_neg a,if_neg b]

private theorem liveOdd {w} {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ} (live : LiveDirectoryPages cells pages) :
    ∀ q∈pages,q%2=1 := by
  intro q hq
  have mem := List.mem_toFinset.mpr hq
  rw [live.2] at mem
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp mem
  exact eq ▸ slot_odd a.2

private theorem cacheWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) :
    sharedLaneWord B pages cells cache j (sharedCacheField B b)=tournamentCacheWord w pages.length (cache b) j := by
  let f := sharedCacheField B b
  have fl : 4*B < f := by dsimp [f,sharedCacheField]; omega
  have hi : f<5*B+1 := by dsimp [f,sharedCacheField]; omega
  have bank : f-(4*B+1)=b := by dsimp [f,sharedCacheField]; omega
  change sharedLaneWord B pages cells cache j f=_
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,le,show ¬(j=0 ∨ pages.length<j) by omega,
      show ¬f<4*B by omega,show f≠4*B by omega,hi,bank]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length<j by omega]

private theorem image {w B b k : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w) (newCache : ℕ → ℕ) (hb : b<B) (uniq : pages.Nodup) (odds : ∀ q∈pages,q%2=1) (found : directorySlot k∈pages)
    (j f : ℕ) (hf : f<sharedBankStride B) :
    sharedLaneWord B pages (cells.update (b,k) v) (Function.update cache b newCache) j f =
      stableBankField B b k pages (cells.update (b,k) v) v newCache j f (sharedLaneWord B pages cells cache j f) := by
  let i := pages.idxOf (directorySlot k)+1
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let n := pages.length
  have ip : 0 < i := by dsimp [i]; omega
  have inside : i ≤ n := by simpa [i,n] using List.idxOf_lt_length_of_mem found
  have pl : p < 4*B := by dsimp [p]; omega
  have ml : m < 4*B := by dsimp [m]; omega
  have cl : 4*B < c := by dsimp [c,sharedCacheField]; omega
  have pp : p%4<2 := by dsimp [p]; omega
  have mm : m%4=2 := by dsimp [m]; omega
  change _=if j=i ∧ f=p then v else if j=i ∧ f=m then _ else if 0<j ∧ f=c then _ else _
  by_cases out : j=0 ∨ pages.length<j
  · have jp : j≠i := by dsimp [n] at inside; omega
    simp only [sharedLaneWord,if_pos out,jp,false_and,if_false]
    by_cases h : 0<j ∧ f=c
    · have lt : pages.length<j := by omega
      simp only [if_pos h,tournamentCacheWord,if_neg (by omega : ¬ j ≤ pages.length)]
    · rw [if_neg h]
  · have pos : 0<j := by omega
    have le : j ≤ pages.length := by omega
    have idx : j-1<pages.length := by omega
    let bucket := pages[j-1]
    have get : pages[j-1]?=some bucket := List.getElem?_eq_getElem idx
    have odd : bucket%2=1 := odds _ (List.mem_of_getElem? get)
    have matchRow : j=i ↔ bucket=directorySlot k := by
      have atIdx : pages.idxOf bucket=j-1 := uniq.idxOf_getElem (j-1) idx
      constructor
      · intro same
        have atTarget : j-1=pages.idxOf (directorySlot k) := by dsimp [i] at same; omega
        rw [atTarget,List.getElem?_idxOf found] at get
        exact (Option.some.inj get).symm
      · intro h; rw [h] at atIdx; dsimp [i]; omega
    by_cases data : f<4*B
    · have nc : ¬(0<j ∧ f=c) := by omega
      by_cases payload : f%4<2
      · have nm : ¬(j=i ∧ f=m) := by omega
        simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_pos payload,
          Finsupp.update_apply,if_neg nm,if_neg nc]
        exact if_congr (identifies uniq pos payload get odd found) rfl rfl
      · have np : ¬(j=i ∧ f=p) := by omega
        by_cases minField : f%4=2
        · simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_neg payload,if_pos minField,if_neg np,if_neg nc]
          by_cases target : j=i ∧ f=m
          · rw [if_pos target]
            have bank : f/4=b := by dsimp [m] at target; omega
            rw [bank,matchRow.mp target.1]
          · rw [if_neg target]
            have err : f/4≠b ∨ bucket≠directorySlot k := by
              by_cases same : bucket=directorySlot k
              · left; intro bank; apply target; exact ⟨matchRow.mpr same,by dsimp [m]; omega⟩
              · exact Or.inr same
            rw [other_cell cells b k (f/4) bucket v odd err]
        · have nm : ¬(j=i ∧ f=m) := by omega
          simp only [sharedLaneWord,if_neg out,if_pos data,if_neg payload,if_neg minField,if_neg np,if_neg nm,if_neg nc]
    · have np : ¬(j=i ∧ f=p) := by omega
      have nm : ¬(j=i ∧ f=m) := by omega
      by_cases header : f=4*B
      · have nc : ¬(0<j ∧ f=c) := by omega
        simp only [sharedLaneWord,if_neg out,if_neg data,if_pos header,if_neg np,if_neg nm,if_neg nc]
      · have good : f<5*B+1 := hf
        simp only [sharedLaneWord,if_neg out,if_neg data,if_neg header,if_pos good,if_neg np,if_neg nm,pos,true_and]
        by_cases isCache : f=c
        · have bank : f-(4*B+1)=b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_pos isCache,bank,Function.update_self,tournamentCacheWord,if_pos le]
        · have bank : f-(4*B+1)≠b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_neg isCache,Function.update_of_ne bank]

private theorem maxword (w : ℕ) : BitVec.ofNat w (2^w-1)= ~~~(0 : BitVec w) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega : 2^w-1<2^w)]

private theorem absent {w} {cells : (ℕ×ℕ) →₀ BitVec w} {pages : List ℕ} (live : LiveDirectoryPages cells pages)
    {q : ℕ} (odd : q%2=1) (fresh : q∉pages) (a p : ℕ) (h : p<2) : cells (a,2*(q/2)+p)=0 := by
  by_contra nz
  apply fresh; apply List.mem_toFinset.mp; rw [live.2]
  refine Finset.mem_image.mpr ⟨(a,2*(q/2)+p),Finsupp.mem_support_iff.mpr nz,?_⟩
  have x := slot_odd (2*(q/2)+p); have y := slot_half (2*(q/2)+p); dsimp only; omega

private theorem emptyRow {w B : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (live : LiveDirectoryPages cells pages) (q : ℕ) (qodd : q%2=1) (fresh : q∉pages) (j f : ℕ)
    (hf : f<sharedBankStride B) :
    sharedLaneWord B (pages++[q]) cells (freshLeafCache w pages.length cache) j f=
      allocatedBankField B q pages.length j f (sharedLaneWord B pages cells cache j f) := by
  let n := pages.length
  have len : (pages++[q]).length=n+1 := by simp [n]
  have z (a : ℕ) (p : ℕ) (hp : p<2) := absent live qodd fresh a p hp
  have mn (a : ℕ) : bankPageMinimum cells a q=2^w-1 := by
    have e : cells (a,2*(q/2))=0 := by simpa using z a 0 (by decide)
    have o := z a 1 (by decide)
    simp [bankPageMinimum,e,o]
  by_cases newest : j=n+1
  · subst j
    have old : sharedLaneWord B pages cells cache (n+1) f=0 := by simp [sharedLaneWord,n]
    have find : (pages++[q])[n]?=some q := by simp [n]
    have pos : ¬(n+1=0 ∨ (pages++[q]).length<n+1) := by omega
    rw [old,sharedLaneWord,if_neg pos,Nat.add_one_sub_one,find,Option.getD_some]
    unfold allocatedBankField
    by_cases small : f<4*B
    · have hne : ¬(n+1=pages.length+1 ∧ f=4*B) := by omega
      rw [if_pos small,if_neg hne]
      by_cases payload : f%4<2
      · rw [if_pos payload,z _ _ payload,if_neg (by omega)]
      · rw [if_neg payload]; by_cases m : f%4=2
        · rw [if_pos m,if_pos ⟨rfl,small,m⟩,mn,maxword]
        · rw [if_neg m,if_neg (by omega)]
    · rw [if_neg small]
      by_cases hdr : f=4*B
      · rw [if_pos hdr,if_pos ⟨rfl,hdr⟩]
      · have nh : ¬(n+1=pages.length+1 ∧ f=4*B) := by omega
        have nm : ¬(n+1=pages.length+1 ∧ f<4*B ∧ f%4=2) := by omega
        have h : f<5*B+1 := hf
        rw [if_neg hdr,if_pos h,if_neg nh,if_neg nm]
        simp [freshLeafCache,n,maxword]
  · have same := newest
    change j≠pages.length+1 at same
    simp only [allocatedBankField,same,false_and,if_false]
    by_cases out : j=0 ∨ n<j
    · have out' : j=0 ∨ (pages++[q]).length<j := by omega
      rw [sharedLaneWord,if_pos out',sharedLaneWord,if_pos out]
    · have before : j-1<pages.length := by dsimp [n] at out; omega
      have inside : ¬(j=0 ∨ (pages++[q]).length<j) := by omega
      change ¬(j=0 ∨ pages.length<j) at out
      simp only [sharedLaneWord,if_neg out,if_neg inside,List.getElem?_append_left before,freshLeafCache,
        Function.update_of_ne same]

private theorem keysAppend {w} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (a q : ℕ) :
    sharedRowKeys cells (pages++[q]) a=insertedKeys pages.length (sharedRowKeys cells pages a) (bankPageMinimum cells a q) := by
  funext j
  by_cases last : j=pages.length+1
  · subst j; simp [sharedRowKeys,insertedKeys]
  · by_cases zero : j=0
    · subst j; simp [sharedRowKeys,insertedKeys]
    by_cases small : j-1<pages.length
    · simp [sharedRowKeys,insertedKeys,last,zero,List.getElem?_append_left small]
    · have outer : (pages++[q]).length ≤ j-1 := by simp; omega
      simp [sharedRowKeys,insertedKeys,last,zero,List.getElem?_eq_none outer,
        List.getElem?_eq_none (by omega : pages.length ≤ j-1)]

private theorem leafFirst (n : ℕ) (keys cache : ℕ → ℕ) (v max : ℕ) :
    refreshTournament (n+1) (insertedKeys n keys v) (Function.update cache (n+1) max) (n+1)=insertedCache n keys cache v := by
  have path : tournamentPath (n+1)=(n+1)::tournamentPath ((n+1)/2) := by rw [tournamentPath,dif_neg (by omega)]
  have first : bankNodeMin (n+1) (insertedKeys n keys v) (Function.update cache (n+1) max) (n+1)=v := by
    simp [bankNodeMin,insertedKeys,show ¬2*(n+1) ≤ n+1 by omega,show ¬2*(n+1)+1 ≤ n+1 by omega]
  simp only [insertedCache,refreshTournament,path,List.foldl_cons,first,Function.update_idem]

private theorem newCaches {w B : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (L : List ℕ) (old newC : ℕ → ℕ → ℕ)
    (j f : ℕ) (hf : f<sharedBankStride B) :
    sharedLaneWord B L cells newC j f=if 0<j ∧ 4*B<f then tournamentCacheWord w L.length (newC (f-(4*B+1))) j
      else sharedLaneWord B L cells old j f := by
  by_cases c : 0<j ∧ 4*B<f
  · let a := f-(4*B+1)
    have ab : a<B := by dsimp [a,sharedBankStride] at *; omega
    have lane : sharedCacheField B a=f := by dsimp [sharedCacheField,a]; omega
    rw [if_pos c,← lane]; simpa only [sharedCacheField,Nat.add_sub_cancel_left] using cacheWord cells L newC ab c.1
  · rw [if_neg c]
    by_cases zero : j=0
    · simp [sharedLaneWord,zero]
    · have small : f<4*B ∨ f=4*B := by omega
      rcases small with small|eq
      · simp [sharedLaneWord,small]
      · simp [sharedLaneWord,eq]

theorem solution : FreshBankLayoutSpec := by
  refine ⟨?_,fun _ _ => newCaches⟩
  intro w B b k cells pages cache v hb live fresh
  let q := directorySlot k
  let L := pages++[q]
  let o := freshLeafCache w pages.length cache
  let after := cells.update (b,k) v
  have found : q∈L := by simp [L]
  have uniq : L.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨live.1,by simp,?_⟩
    intro a ha b h eq
    obtain rfl : b=q := by simpa using h
    apply fresh
    change q∈pages
    rwa [←eq]
  have odds (a : ℕ) (mem : a∈L) : a%2=1 := by
    rcases List.mem_append.mp mem with old|here
    · exact liveOdd live a old
    · obtain rfl : a=q := by simpa using here
      exact slot_odd k
  have fq : q∉pages := fresh
  have idx : L.idxOf q=pages.length := by simp [L,List.idxOf_append_of_notMem fq]
  refine ⟨emptyRow cells pages cache live q (slot_odd k) fresh,?_,?_⟩
  · intro j f hf
    have h := image cells L o v (o b) hb uniq odds found j f hf
    have same : Function.update o b (o b)=o := by
      funext a; by_cases eq : a=b <;> simp [eq,Function.update_of_ne]
    rw [same] at h; rw [h]; unfold stableBankField; change (if j=L.idxOf q+1 ∧ f=4*b+k%2 then _ else
        if j=L.idxOf q+1 ∧ f=4*b+2 then _ else if 0<j ∧ f=sharedCacheField B b then _ else _)=_
    rw [idx]
    by_cases a : j=pages.length+1 ∧ f=4*b+k%2
    · rw [if_pos a,if_pos a]
    rw [if_neg a,if_neg a]; by_cases m : j=pages.length+1 ∧ f=4*b+2
    · rw [if_pos m,if_pos m]
    rw [if_neg m,if_neg m]; by_cases c : 0<j ∧ f=sharedCacheField B b
    · rw [if_pos c,c.2]; exact (cacheWord cells L o hb c.1).symm
    · rw [if_neg c]
  · intro occupied a
    change refreshTournament _ (sharedRowKeys after L a) (o a) _=afterBankCache B cells pages cache b k v a
    rw [show sharedRowKeys after L a=insertedKeys pages.length (sharedRowKeys after pages a) (bankPageMinimum after a q) from keysAppend _ _ _ _]
    rw [show o a=Function.update (cache a) (pages.length+1) (2^w-1) from rfl,leafFirst]
    simp only [afterBankCache,if_neg fresh,if_pos occupied]
    rfl
