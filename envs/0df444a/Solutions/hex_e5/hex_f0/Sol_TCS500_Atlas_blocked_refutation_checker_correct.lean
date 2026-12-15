-- Prove2me | solution 1 for TCS500.Atlas.blocked_refutation_checker_correct
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:07:54.412205+00:00
-- url     : https://prove2.me/submissions/fb5e7a21-c9bf-4b7a-871e-736960771d40

import Mathlib
import Definitions.hex_64.hex_80.Def_AtlasCNFRefutationChecker
open AtlasA AtlasCNFRefutation

private abbrev Holds (v : Nat → Bool) (C : Clause) := ∃ l ∈ C, v l.2 = l.1

private theorem neg_bit {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

private theorem legal_model {G : CNF3} {C : Clause} (ok : legal G C = true)
    (sat : satisfiable G) : satisfiable (C :: G) := by
  classical
  obtain ⟨v,hv⟩ := sat
  have keep (hc : Holds v C) : satisfiable (C :: G) := ⟨v,by simpa using And.intro hc hv⟩
  simp only [legal,Bool.or_eq_true,weakening,resolution,blocked,List.any_eq_true,
    List.all_eq_true,List.contains_iff_mem,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff,bne_iff_ne] at ok
  rcases ok with ((⟨A,hA,hsub⟩ | ⟨A,hA,p,hp,B,hB,⟨_,ha⟩,hb⟩) | ⟨p,hp,hblock⟩)
  · obtain ⟨l,hl,holds⟩ := hv A hA
    exact keep ⟨l,hsub l hl,holds⟩
  · obtain ⟨a,ia,ea⟩ := hv A hA
    obtain ⟨b,ib,eb⟩ := hv B hB
    rcases ha a ia with rfl | ya
    · rcases hb b ib with rfl | yb
      · simp [opposite,ea] at eb
      · exact keep ⟨b,yb,eb⟩
    · exact keep ⟨a,ya,ea⟩
  · by_cases hc : Holds v C
    · exact keep hc
    · let w := Function.update v p.2 p.1
      refine ⟨w,?_⟩
      intro B hB
      rcases List.mem_cons.mp hB with rfl | old
      · exact ⟨p,hp,by simp [w]⟩
      · obtain ⟨l,il,vl⟩ := hv B old
        by_cases same : l.2 = p.2
        · have off : v p.2 ≠ p.1 := fun h => hc ⟨p,hp,h⟩
          have lp : l = opposite p := by
            refine Prod.ext ?_ same
            have ne : l.1 ≠ p.1 := by rwa [← vl,same]
            exact neg_bit ne
          rcases hblock B old with absent | ⟨a,ia,ne,ib⟩
          · exact False.elim (absent (List.contains_iff_mem.mpr (lp ▸ il)))
          · refine ⟨opposite a,ib,?_⟩
            have za : v a.2 ≠ a.1 := fun h => hc ⟨a,ia,h⟩
            change Function.update v p.2 p.1 a.2 = !a.1
            rw [Function.update_of_ne ne]
            exact neg_bit za
        · exact ⟨l,il,by simpa [w,Function.update_of_ne same] using vl⟩

private theorem replay_sound (F T : CNF3) (ok : replay F T = true) : ¬satisfiable F := by
  induction T generalizing F with
  | nil =>
    have he : ([] : Clause) ∈ F := by simpa [replay] using ok
    rintro ⟨v,h⟩
    simpa using h [] he
  | cons C T ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp ok
    exact fun hs => ih _ ht (legal_model hc hs)

private inductive Grow : CNF3 → CNF3 → Prop where
  | refl (G) : Grow G G
  | add {G H C} : Grow G H → legal H C = true → Grow G (C :: H)
private theorem grow_trans {G H K} (a : Grow G H) (b : Grow H K) : Grow G K := by
  induction b with
  | refl => exact a
  | add _ h ih => exact .add ih h
private theorem grow_sub {G H} (a : Grow G H) : ∀ C ∈ G, C ∈ H := by
  intro C h; induction a with
  | refl => exact h
  | add _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem grow_finish {G H} (a : Grow G H) : ∀ T, replay H T = true → ∃ U, replay G U = true := by
  induction a with
  | refl => exact fun T h => ⟨T,h⟩
  | @add H C _ hc ih =>
    intro T ht
    exact ih (C :: T) (by simp [replay,hc,ht])

private theorem consequence {G : CNF3} {A C : Clause} (hA : A ∈ G) (sub : ∀ a ∈ A, a ∈ C) :
    legal G C = true := by
  simp only [legal,Bool.or_eq_true]
  left; left
  simpa only [weakening,List.any_eq_true,List.all_eq_true,List.contains_iff_mem] using Exists.intro A (And.intro hA sub)

private theorem cut {G : CNF3} {D : Clause} {i : Nat} (a : ((true,i)::D) ∈ G) (b : ((false,i)::D) ∈ G) :
    legal G D = true := by
  simp only [legal,Bool.or_eq_true]
  left; right
  simp only [resolution,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
    List.contains_iff_mem,beq_iff_eq]
  exact ⟨_,a,(true,i),List.mem_cons_self,_,b,⟨List.mem_cons_self,fun _ h => List.mem_cons.mp h⟩,
    fun _ h => List.mem_cons.mp h⟩

private theorem build_clause (F : CNF3) (hu : ¬satisfiable F) (xs : List Nat) (G : CNF3)
    (incl : ∀ C ∈ F, C ∈ G) (D : Clause) (v : Nat → Bool)
    (covers : ∀ C ∈ F, ∀ l ∈ C, l.2 ∈ xs ∨ (!v l.2,l.2) ∈ D) :
    ∃ H, Grow G H ∧ D ∈ H := by
  classical
  induction xs generalizing G D v with
  | nil =>
    have fails : ¬ ∀ C ∈ F, Holds v C := fun h => hu ⟨v,h⟩
    push Not at fails
    obtain ⟨C,hC,bad⟩ := fails
    have sub (l) (hl : l ∈ C) : l ∈ D := by
      have h := (covers C hC l hl).resolve_left (by simp)
      have ne : v l.2 ≠ l.1 := bad l hl
      have eq : (!v l.2,l.2) = l := by
        exact Prod.ext (neg_bit ne.symm).symm rfl
      exact eq ▸ h
    exact ⟨D :: G,.add (.refl _) (consequence (incl C hC) sub),List.mem_cons_self⟩
  | cons i xs ih =>
    have child (b : Bool) (H : CNF3) (inc : ∀ C ∈ F, C ∈ H) :
        ∃ K, Grow H K ∧ ((b,i)::D) ∈ K := by
      apply ih H inc _ (Function.update v i (!b))
      intro C hC l hl
      by_cases h : l.2 = i
      · right; simp [h]
      · rcases covers C hC l hl with mem | mem
        · exact Or.inl ((List.mem_cons.mp mem).resolve_left h)
        · exact Or.inr (List.mem_cons_of_mem _ (by simpa [Function.update_of_ne h] using mem))
    obtain ⟨H,hH,hA⟩ := child true G incl
    obtain ⟨K,hK,hB⟩ := child false H (fun C h => grow_sub hH C (incl C h))
    exact ⟨D :: K,.add (grow_trans hH hK) (cut (grow_sub hK _ hA) hB),List.mem_cons_self⟩

private theorem replay_complete (F : CNF3) (hu : ¬satisfiable F) : ∃ T, replay F T = true := by
  let xs := F.flatten.map Prod.snd
  obtain ⟨H,g,h⟩ := build_clause F hu xs F (fun _ h => h) [] (fun _ => false) (fun C hC l hl =>
    Or.inl (List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨C,hC,hl⟩,rfl⟩))
  exact grow_finish g [] (by simpa [replay] using h)

private theorem unpack (a b : Bits) : readPack (pack a ++ b) = some (a,b) := by
  simp [readPack,pack,List.append_assoc]

private theorem little_bit (ds : Bits) (i : Nat) :
    (little ds).testBit i = ds[i]?.getD false := by
  induction ds generalizing i with
  | nil => simp [little]
  | cons b ds ih => cases i <;> simp [little,Nat.testBit_bit_succ,ih]

private theorem read_bin (n : Nat) : little (bin n).reverse = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [little_bit]
  simp only [bin,← List.map_reverse,List.reverse_reverse,List.getElem?_map]
  by_cases h : i < n.log2 + 1
  · simp [h]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le (Nat.lt_log2_self (n := n)) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))

private theorem read_number (n : Nat) (tail : Bits) :
    readNat (codeNat n ++ tail) = some (n,tail) := by
  simp [readNat,codeNat,unpack,read_bin]

private theorem read_list {α : Type} (enc : α → Bits) (one : Bits → Option (α × Bits))
    (inv : ∀ a r, one (enc a ++ r) = some (a,r)) (xs : List α) (r : Bits) :
    readMany one xs.length (xs.flatMap enc ++ r) = some (xs,r) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [readMany,List.append_assoc,inv,ih]

private theorem read_counted {α : Type} (enc : α → Bits) (one : Bits → Option (α × Bits))
    (inv : ∀ a r, one (enc a ++ r) = some (a,r))
    (pos : ∀ a, 0 < (enc a).length) (xs : List α) (r : Bits) :
    counted one ((codeNat xs.length ++ xs.flatMap enc) ++ r) = some (xs,r) := by
  have len : xs.length ≤ (xs.flatMap enc).length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.length_cons,List.flatMap_cons,List.length_append]; have := pos a; omega
  have guard : xs.length ≤ (xs.flatMap enc ++ r).length := by rw [List.length_append]; omega
  unfold counted
  rw [List.append_assoc,read_number]
  change (if _ then _ else _) = _
  rw [if_pos guard]
  exact read_list enc one inv xs r

private def litCode (l : Lit) := l.1 :: codeNat l.2
private def clauseCode (C : Clause) := codeNat C.length ++ C.flatMap litCode
private theorem read_lit (a : Lit) (r : Bits) : literal (litCode a ++ r) = some (a,r) := by
  simp [literal,litCode,read_number]
private theorem read_clause (C : Clause) (r : Bits) :
    counted literal (clauseCode C ++ r) = some (C,r) :=
  read_counted litCode literal read_lit (by simp [litCode]) C r
private theorem read_formula (F : CNF3) (r : Bits) :
    parseCNF (cnfBytes F ++ r) = some (F,r) := by
  apply read_counted clauseCode (counted literal) read_clause
  intro C
  simp [clauseCode,codeNat,pack]
private theorem whole (F : CNF3) : parseCNF (cnfBytes F) = some (F,[]) := by
  simpa using read_formula F []

private theorem exact_bytes (x : Bits) : acceptBytes x = true ↔ verifier x := by
  constructor
  · unfold acceptBytes
    cases hp : readPack x with
    | none => simp
    | some pair =>
      obtain ⟨f,p⟩ := pair
      cases hf : parseCNF f with
      | none => simp [hf]
      | some a =>
        obtain ⟨F,s⟩ := a
        cases s with
        | cons _ _ => simp [hf]
        | nil =>
          cases ht : parseCNF p with
          | none => simp [hf,ht]
          | some b =>
            obtain ⟨T,u⟩ := b
            cases u with
            | cons _ _ => simp [hf,ht]
            | nil =>
              intro yes
              simp only [hf,ht,Id.run_pure,Bool.and_eq_true] at yes
              obtain ⟨eq,ok⟩ := yes
              exact ⟨F,T,beq_iff_eq.mp eq,ok⟩
  · rintro ⟨F,T,rfl,h⟩
    simp [acceptBytes,AtlasA.pair,unpack,whole,h]


private theorem all_lengths (F : CNF3) (π : Bits)
    (ha : acceptBytes (pair (cnfBytes F) π) = true) : ¬satisfiable F := by
  obtain ⟨G,T,eq,ok⟩ := (exact_bytes _).1 ha
  have ep := congrArg readPack eq
  simp only [AtlasA.pair,unpack,Option.some.injEq,Prod.mk.injEq] at ep
  have ef := congrArg parseCNF ep.1
  simp only [whole,Option.some.injEq,Prod.mk.injEq,and_true] at ef
  exact ef ▸ replay_sound G T ok

theorem solution :
    (∀ x : Bits, acceptBytes x = true ↔ verifier x) ∧
    (∀ F T : CNF3, acceptBytes (pair (cnfBytes F) (cnfBytes T)) = replay F T) ∧
    (∀ (F : CNF3) (π : Bits), acceptBytes (pair (cnfBytes F) π) = true → ¬satisfiable F) ∧
    (∀ F : CNF3, (∃ T : CNF3, replay F T = true) ↔ ¬satisfiable F) := by
  exact ⟨exact_bytes, fun F T => by simp [acceptBytes,AtlasA.pair,unpack,whole],
    all_lengths, fun F => ⟨fun ⟨T,h⟩ => replay_sound F T h, replay_complete F⟩⟩
