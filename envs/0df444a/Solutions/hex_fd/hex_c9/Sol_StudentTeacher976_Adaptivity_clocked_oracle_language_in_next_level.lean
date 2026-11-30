-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.clocked_oracle_language_in_next_level
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:10.677547+00:00
-- url     : https://prove2.me/submissions/f960fd72-e3bf-418f-a2e3-f39a94ca921b

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_21.hex_d2.Def_QAdvFew_PoQOracle_OTM
import Definitions.hex_24.hex_d8.Def_StudentTeacher976_Adaptivity_DFA
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_0e.hex_a1.Def_StudentTeacher976_Adaptivity_OracleProtocol
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_13.hex_fd.Thm_StudentTeacher976_Adaptivity_pure_bounded_iteration
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Theorems.hex_e4.hex_b7.Thm_StudentTeacher976_Adaptivity_clocked_oracle_pure_simulation

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteCodec
open Turing.MultiTapeTM

 noncomputable def decode {α : Type} [Fintype α] [Inhabited α] (enc : α ↪ List Bool) (w : List Bool) : α := by
   classical
   exact ((Finset.univ.toList).find? fun a => enc a == w).getD default

 theorem decode_enc {α : Type} [Fintype α] [Inhabited α] (enc : α ↪ List Bool) (a : α) : decode enc (enc a) = a := by
   classical
   have hex : ((Finset.univ.toList).find? fun b => enc b == enc a).isSome := by
     apply List.find?_isSome.mpr
     exact ⟨a, by simp, by simp⟩
   unfold decode
   cases hf : (Finset.univ.toList.find? fun b => enc b == enc a) with
   | none => simp [hf] at hex
   | some b =>
     have hb : enc b = enc a := by simpa using List.find?_some hf
     have he := enc.injective hb
     simp [hf, he]

 theorem decode_poly {α : Type} [Fintype α] [Inhabited α] (enc : α ↪ List Bool) :
     ComputableTidilyInPolyTime (decode enc) encBits enc := by
   classical
   apply ComputableTidilyInPolyTime.optionGetDWithInput
   · apply ComputableTidilyInPolyTime.findWithInput (encA := enc)
     · exact ComputableTidilyInPolyTime.const Finset.univ.toList
     · apply ComputableTidilyInPolyTime.beq
       · exact (ComputableTidilyInPolyTime.encode enc).comp (ComputableTidilyInPolyTime.snd encBits enc)
       · exact ComputableTidilyInPolyTime.fst encBits enc
   · exact ComputableTidilyInPolyTime.const default

 noncomputable def decoder {α : Type} [Fintype α] [Inhabited α] (enc : α ↪ List Bool) : Decoder enc where
   decode := decode enc
   decode_enc := decode_enc enc
   computable := (ComputableInPolyTime.of_tidy (decode_poly enc)).exists_degree

 def encFin (n : ℕ) : Fin n ↪ List Bool where
   toFun := fun a => List.replicate a.val true
   inj' := by
     intro a b h
     apply Fin.ext
     simpa using congrArg List.length h

end StudentTeacher976.Adaptivity.FiniteCodec
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeBinary
open Turing QAdvFew.PoQOracle

 def tracks (g : ℕ) := 2*(g+2)+1
 def workSlot (g : ℕ) (j : Fin (g+2)) : Fin (tracks g) := ⟨j.val, by unfold tracks; omega⟩
 def querySlot (g : ℕ) (j : Fin (g+2)) : Fin (tracks g) := ⟨g+2+j.val, by unfold tracks; omega⟩
 def originSlot (g : ℕ) : Fin (tracks g) := ⟨2*(g+2), by unfold tracks; omega⟩

 def oneHot (g : ℕ) (a : Fin (g+3)) (j : Fin (g+2)) : Option Bool :=
   if a.val = j.val+1 then some true else none

 theorem oneHot_injective (g : ℕ) : Function.Injective (oneHot g) := by
   intro a b h
   apply Fin.ext
   by_cases ha : a.val = 0
   · by_cases hb : b.val = 0
     · omega
     · let j : Fin (g+2) := ⟨b.val-1, by omega⟩
       have he := congrArg (fun f => f j) h
       have ha' : a.val ≠ j.val+1 := by dsimp [j]; omega
       have hb' : b.val = j.val+1 := by dsimp [j]; omega
       simp [oneHot, ha', hb'] at he
   · let j : Fin (g+2) := ⟨a.val-1, by omega⟩
     have he := congrArg (fun f => f j) h
     have ha' : a.val = j.val+1 := by dsimp [j]; omega
     have hb' : b.val = j.val+1 := by
       by_contra hh
       simp [oneHot, ha', hh] at he
     omega

 noncomputable def decode (g : ℕ) (f : Fin (g+2) → Option Bool) : Fin (g+3) := by
   classical
   exact if h : ∃ a, oneHot g a = f then h.choose else 0

 theorem decode_oneHot (g : ℕ) (a : Fin (g+3)) : decode g (oneHot g a) = a := by
   classical
   have h : ∃ b, oneHot g b = oneHot g a := ⟨a, rfl⟩
   unfold decode
   rw [dif_pos h]
   exact oneHot_injective g h.choose_spec

 @[simp] theorem oneHot_zero (g : ℕ) (j : Fin (g+2)) : oneHot g 0 j = none := by
   unfold oneHot
   rw [if_neg (by simp <;> omega)]

 def direction (m : Fin 3) : SignType := if m = 0 then .neg else if m = 1 then .zero else .pos

 theorem direction_cast (m : Fin 3) : (direction m).cast (α := ℤ) = (m.val : ℤ)-1 := by
   fin_cases m <;> rfl

 inductive State (k : ℕ)
   | initial | copy | rewind | run (q : Fin (k+6))
   deriving DecidableEq, Fintype

 def moves (g : ℕ) (wm qm : SignType) (i : Fin (tracks g)) : SignType :=
   if i.val < g+2 then wm else if i.val < 2*(g+2) then qm else wm

 def movingAction (g k : ℕ) (next : Option (State k)) (wm qm : SignType) : Action (tracks g) Bool (State k) where
   inputTape := 0
   workTapes := fun i => (none, moves g wm qm i)
   output := none
   state := next

 def writeAction (g k : ℕ) (next : Option (State k)) (out : Option Bool)
     (wa qa : Fin (g+3)) (im wm qm : SignType) : Action (tracks g) Bool (State k) where
   inputTape := im
   workTapes := fun i =>
     if hw : i.val < g+2 then (some (oneHot g wa ⟨i.val, hw⟩), wm)
     else if hq : i.val < 2*(g+2) then (some (oneHot g qa ⟨i.val-(g+2), by omega⟩), qm)
     else (none, wm)
   output := out
   state := next

 def resultState {k : ℕ} (q : Fin (k+6)) : Option (State k) :=
   if q = 1 ∨ q = 2 then none else some (.run q)

 def resultBit {k : ℕ} (q : Fin (k+6)) : Option Bool :=
   if q = 1 then some true else if q = 2 then some false else none

 noncomputable def machine (V : OTM) : MultiTapeTM (tracks V.g) Bool (State V.k) :=
   MultiTapeTM.ofTr .initial fun s input read => match s with
     | .initial =>
       { inputTape := 0
         workTapes := fun i => (if i = originSlot V.g then some (some true) else none, 0)
         output := none
         state := some .copy }
     | .copy => match input with
       | some bit => writeAction V.g V.k (some .copy) none (OTM.symOf V.g bit) 0 .pos .pos .zero
       | none => movingAction V.g V.k (some .rewind) .zero .zero
     | .rewind => if read (originSlot V.g) = some true then movingAction V.g V.k (some (.run 0)) .zero .zero
       else movingAction V.g V.k (some .rewind) .neg .zero
     | .run q => if q = 3 then movingAction V.g V.k (some (.run 5)) .zero .zero
       else
         let wa := decode V.g (fun j => read (workSlot V.g j))
         let qa := decode V.g (fun j => read (querySlot V.g j))
         let d := V.δ q wa qa
         writeAction V.g V.k (resultState d.1) (resultBit d.1) d.2.1 d.2.2.2.1
           .zero (direction d.2.2.1) (direction d.2.2.2.2)

end StudentTeacher976.Adaptivity.NativeBinary
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeBinary
open Turing QAdvFew.PoQOracle

 def encodedTapes (g : ℕ) (w q : ℤ → Fin (g+3)) (i : Fin (tracks g)) (z : ℤ) : Option Bool :=
   if hw : i.val < g+2 then oneHot g (w z) ⟨i.val, hw⟩
   else if hq : i.val < 2*(g+2) then oneHot g (q z) ⟨i.val-(g+2), by omega⟩
   else if z = 0 then some true else none

 def positions (g : ℕ) (wh qh : ℤ) (i : Fin (tracks g)) : ℤ :=
   if i.val < g+2 then wh else if i.val < 2*(g+2) then qh else wh

 def cfg (V : OTM) (x : List Bool) (s : Option (State V.k)) (ip : Fin (x.length+2))
     (w q : ℤ → Fin (V.g+3)) (wh qh : ℤ) (out : List Bool) : Turing.Cfg (tracks V.g) Bool (State V.k) x where
   state := s
   inputPos := ip
   workTapes := encodedTapes V.g w q
   workTapePos := positions V.g wh qh
   output := out

 theorem work_read (V : OTM) (x : List Bool) (s : Option (State V.k)) (ip : Fin (x.length+2))
     (w q : ℤ → Fin (V.g+3)) (wh qh : ℤ) (out : List Bool) (j : Fin (V.g+2)) :
     (cfg V x s ip w q wh qh out).workTapeSymbols (workSlot V.g j) = oneHot V.g (w wh) j := by
   simp [cfg, Turing.Cfg.workTapeSymbols, encodedTapes, positions, workSlot]

 theorem query_read (V : OTM) (x : List Bool) (s : Option (State V.k)) (ip : Fin (x.length+2))
     (w q : ℤ → Fin (V.g+3)) (wh qh : ℤ) (out : List Bool) (j : Fin (V.g+2)) :
     (cfg V x s ip w q wh qh out).workTapeSymbols (querySlot V.g j) = oneHot V.g (q qh) j := by
   have hlo : ¬ V.g+2+j.val < V.g+2 := by omega
   have hhi : V.g+2+j.val < 2*(V.g+2) := by omega
   simp [cfg, Turing.Cfg.workTapeSymbols, encodedTapes, positions, querySlot, hlo, hhi]

 theorem origin_read (V : OTM) (x : List Bool) (s : Option (State V.k)) (ip : Fin (x.length+2))
     (w q : ℤ → Fin (V.g+3)) (wh qh : ℤ) (out : List Bool) :
     (cfg V x s ip w q wh qh out).workTapeSymbols (originSlot V.g) =
       if wh = 0 then some true else none := by
   have hlo : ¬ 2*(V.g+2) < V.g+2 := by omega
   simp [cfg, Turing.Cfg.workTapeSymbols, encodedTapes, positions, originSlot, hlo]

 theorem oneHot_update (g : ℕ) (w : ℤ → Fin (g+3)) (p : ℤ) (a : Fin (g+3)) (j : Fin (g+2)) :
     (fun z => oneHot g (Function.update w p a z) j) =
       Function.update (fun z => oneHot g (w z) j) p (oneHot g a j) := by
   funext z
   by_cases h : z = p <;> simp [Function.update, h]

 theorem encoded_work_region (g : ℕ) (w q : ℤ → Fin (g+3)) (i : Fin (tracks g))
     (hw : i.val < g+2) : encodedTapes g w q i = fun z => oneHot g (w z) ⟨i.val, hw⟩ := by
   funext z
   unfold encodedTapes
   rw [dif_pos hw]

 theorem encoded_query_region (g : ℕ) (w q : ℤ → Fin (g+3)) (i : Fin (tracks g))
     (hw : ¬ i.val < g+2) (hq : i.val < 2*(g+2)) :
     encodedTapes g w q i = fun z => oneHot g (q z) ⟨i.val-(g+2), by omega⟩ := by
   funext z
   unfold encodedTapes
   rw [dif_neg hw, dif_pos hq]

 theorem encoded_origin_region (g : ℕ) (w q : ℤ → Fin (g+3)) (i : Fin (tracks g))
     (hw : ¬ i.val < g+2) (hq : ¬ i.val < 2*(g+2)) :
     encodedTapes g w q i = fun z => if z = 0 then some true else none := by
   funext z
   unfold encodedTapes
   rw [dif_neg hw, dif_neg hq]

 theorem apply_write (V : OTM) (x : List Bool) (s next : Option (State V.k)) (ip : Fin (x.length+2))
     (w q : ℤ → Fin (V.g+3)) (wh qh : ℤ) (out : List Bool) (outBit : Option Bool)
     (wa qa : Fin (V.g+3)) (im wm qm : SignType) :
     (writeAction V.g V.k next outBit wa qa im wm qm).apply (cfg V x s ip w q wh qh out) =
       cfg V x next (moveInputPos ip im) (Function.update w wh wa) (Function.update q qh qa)
         (wh+wm.cast) (qh+qm.cast) (out++outBit.toList) := by
   apply Turing.Cfg.ext
   · rfl
   · rfl
   · funext i
     by_cases hw : i.val < V.g+2
     · simp only [Action.apply, writeAction, cfg, positions, hw, ↓reduceDIte, ↓reduceIte]
       rw [encoded_work_region V.g w q i hw,
         encoded_work_region V.g (Function.update w wh wa) (Function.update q qh qa) i hw]
       exact (oneHot_update _ _ _ _ _).symm
     · by_cases hq : i.val < 2*(V.g+2)
       · simp only [Action.apply, writeAction, cfg, positions, hw, hq, ↓reduceDIte, ↓reduceIte]
         rw [encoded_query_region V.g w q i hw hq,
           encoded_query_region V.g (Function.update w wh wa) (Function.update q qh qa) i hw hq]
         exact (oneHot_update _ _ _ _ _).symm
       · simp only [Action.apply, writeAction, cfg, positions, hw, hq, ↓reduceDIte, ↓reduceIte]
         rw [encoded_origin_region V.g w q i hw hq,
           encoded_origin_region V.g (Function.update w wh wa) (Function.update q qh qa) i hw hq]
   · funext i
     by_cases hw : i.val < V.g+2
     · simp only [Action.apply, writeAction, cfg, positions, hw, ↓reduceDIte, ↓reduceIte]
     · by_cases hq : i.val < 2*(V.g+2) <;>
         simp only [Action.apply, writeAction, cfg, positions, hw, hq, ↓reduceDIte, ↓reduceIte]
   · rfl

 theorem apply_moving (V : OTM) (x : List Bool) (s next : Option (State V.k)) (ip : Fin (x.length+2))
     (w q : ℤ → Fin (V.g+3)) (wh qh : ℤ) (out : List Bool) (wm qm : SignType) :
     (movingAction V.g V.k next wm qm).apply (cfg V x s ip w q wh qh out) =
       cfg V x next ip w q (wh+wm.cast) (qh+qm.cast) out := by
   apply Turing.Cfg.ext
   · rfl
   · simp [Action.apply, movingAction, cfg]
   · rfl
   · funext i
     by_cases hw : i.val < V.g+2
     · simp [Action.apply, movingAction, cfg, positions, moves, hw]
     · by_cases hq : i.val < 2*(V.g+2) <;>
         simp [Action.apply, movingAction, cfg, positions, moves, hw, hq]
   · simp [Action.apply, movingAction, cfg]

end StudentTeacher976.Adaptivity.NativeBinary
end

section
set_option autoImplicit false
namespace QAdvFew.PoQOracle.OTM

private theorem halted_state (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ)
    (h : (M.result O x t).isSome) :
    (M.runCfg O x t).state = 1 ∨ (M.runCfg O x t).state = 2 := by
  unfold result at h
  dsimp only at h
  split at h
  · exact Or.inl ‹_›
  · split at h
    · exact Or.inr ‹_›
    · simp at h

 theorem runCfg_stable (M : OTM) (O : Oracle) (x : List Bool) (t s : ℕ)
    (h : (M.result O x t).isSome) : M.runCfg O x (t + s) = M.runCfg O x t := by
  have hstep : M.step O (M.runCfg O x t) = M.runCfg O x t := by
    simp [step, halted_state M O x t h]
  have hiter : ∀ s, (M.step O)^[s] (M.runCfg O x t) = M.runCfg O x t := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', ih, hstep]
  unfold runCfg
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact hiter s

 theorem result_stable (M : OTM) (O : Oracle) (x : List Bool) (t s : ℕ)
    (h : (M.result O x t).isSome) : M.result O x (t + s) = M.result O x t := by
  unfold result
  rw [runCfg_stable M O x t s h]

 theorem output_stable (M : OTM) (O : Oracle) (x : List Bool) (t s : ℕ)
    (h : (M.result O x t).isSome) : M.output O x (t + s) = M.output O x t := by
  unfold output
  rw [runCfg_stable M O x t s h]

 theorem result_of_le (M : OTM) (O : Oracle) (x : List Bool) (t u : ℕ)
    (h : (M.result O x t).isSome) (htu : t ≤ u) : M.result O x u = M.result O x t := by
  rw [← Nat.add_sub_of_le htu]
  exact result_stable M O x t (u - t) h

 theorem output_of_le (M : OTM) (O : Oracle) (x : List Bool) (t u : ℕ)
    (h : (M.result O x t).isSome) (htu : t ≤ u) : M.output O x u = M.output O x t := by
  rw [← Nat.add_sub_of_le htu]
  exact output_stable M O x t (u - t) h

end QAdvFew.PoQOracle.OTM
end

section
set_option autoImplicit false
namespace QAdvFew.PoQOracle.OTM

private theorem bitOf_zero (g : ℕ) : bitOf (0 : Fin (g + 3)) = none := by
  simp (disch := omega) [bitOf, Fin.ext_iff, Nat.mod_eq_of_lt]

private theorem readBits_nat {g : ℕ} (tape : ℤ → Fin (g + 3)) (hi : ℤ) :
    readBits tape hi = (((List.range (hi + 1).toNat).map
      (fun j : ℕ => bitOf (tape (j : ℤ)))).takeWhile (·.isSome)).reduceOption := by
  unfold readBits
  change ((List.map (fun j : ℤ => bitOf (tape j))
      ((List.range (hi + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = _
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

private theorem takeWhile_none (A B : List (Option Bool)) :
    (A ++ none :: B).takeWhile (·.isSome) = A.takeWhile (·.isSome) := by
  induction A with
  | nil => rfl
  | cons a A ih => cases a <;> simp [List.takeWhile, ih]

private theorem readBits_more {g : ℕ} (tape : ℤ → Fin (g + 3)) (n extra : ℕ)
    (hblank : tape (n : ℤ) = 0) :
    ((((List.range (n + extra)).map (fun j : ℕ => bitOf (tape (j : ℤ)))).takeWhile (·.isSome)).reduceOption) =
      ((((List.range n).map (fun j : ℕ => bitOf (tape (j : ℤ)))).takeWhile (·.isSome)).reduceOption) := by
  rw [List.range_add, List.map_append, List.map_map]
  cases extra with
  | zero => simp
  | succ e =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, Function.comp_apply, Nat.add_zero, hblank, bitOf_zero, takeWhile_none]

 theorem readBits_of_le {g : ℕ} (tape : ℤ → Fin (g + 3)) (lo hi : ℤ)
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hblank : tape (lo + 1) = 0) :
    readBits tape hi = readBits tape lo := by
  rw [readBits_nat, readBits_nat]
  have hn : (lo + 1).toNat ≤ (hi + 1).toNat := by omega
  have heq : (hi + 1).toNat = (lo + 1).toNat + ((hi + 1).toNat - (lo + 1).toNat) := by omega
  rw [heq]
  apply readBits_more
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ lo + 1), Int.natCast_natAbs] using hblank

structure TapeValid {g : ℕ} (tape : ℤ → Fin (g + 3)) (head lo hi : ℤ) : Prop where
  lo_head : lo ≤ head
  head_hi : head ≤ hi
  lo_zero : lo ≤ 0
  zero_hi : 0 ≤ hi
  outside : ∀ i, i < lo ∨ hi < i → tape i = 0

 theorem TapeValid.update_move {g : ℕ} {tape : ℤ → Fin (g + 3)} {head lo hi : ℤ}
    (h : TapeValid tape head lo hi) (a : Fin (g + 3)) (newhead : ℤ) :
    TapeValid (Function.update tape head a) newhead (min lo newhead) (max hi newhead) := by
  constructor
  · exact min_le_right _ _
  · exact le_max_right _ _
  · exact le_trans (min_le_left _ _) h.lo_zero
  · exact le_trans h.zero_hi (le_max_left _ _)
  · intro i hiout
    have hiold : i < lo ∨ hi < i := by rcases hiout with hl | hr <;> omega
    have hne : i ≠ head := by rcases hiold with hl | hr <;> have := h.lo_head <;> have := h.head_hi <;> omega
    rw [Function.update_of_ne hne]
    exact h.outside i hiold

structure Valid (M : OTM) (c : M.Cfg) : Prop where
  work : TapeValid c.work c.wh c.wlo c.whi
  query : TapeValid c.query c.qh c.qlo c.qhi

 theorem valid_init (M : OTM) (x : List Bool) : Valid M (M.init x) := by
  constructor
  · constructor
    · rfl
    · dsimp [init]; omega
    · rfl
    · dsimp [init]; omega
    · intro i hi
      simp only [init] at *
      rw [if_neg (by rcases hi with h | h <;> omega)]
  · constructor
    · rfl
    · rfl
    · rfl
    · rfl
    · intro i hi; rfl

 theorem valid_step (M : OTM) (O : Oracle) (c : M.Cfg) (h : Valid M c) : Valid M (M.step O c) := by
  unfold step
  split
  · exact h
  · split
    · exact ⟨h.work, h.query⟩
    · constructor
      · exact h.work.update_move _ _
      · exact h.query.update_move _ _

 theorem valid_runCfg (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) : Valid M (M.runCfg O x t) := by
  induction t with
  | zero => exact valid_init M x
  | succ t ih =>
    rw [runCfg, Function.iterate_succ_apply']
    change Valid M (M.step O (M.runCfg O x t))
    exact valid_step M O _ ih

structure CoreEq (M : OTM) (c d : M.Cfg) : Prop where
  state : c.state = d.state
  work : c.work = d.work
  wh : c.wh = d.wh
  query : c.query = d.query
  qh : c.qh = d.qh

 theorem TapeValid.readBits_eq {g : ℕ} {tape : ℤ → Fin (g + 3)} {h h' l l' u u' : ℤ}
    (ht : TapeValid tape h l u) (ht' : TapeValid tape h' l' u') :
    readBits tape u = readBits tape u' := by
  rcases le_total u u' with hle | hle
  · exact (readBits_of_le tape u u' ht.zero_hi hle (ht.outside _ (by omega))).symm
  · exact readBits_of_le tape u' u ht'.zero_hi hle (ht'.outside _ (by omega))

 theorem coreEq_step (M : OTM) (O : Oracle) (c d : M.Cfg)
    (hc : Valid M c) (hd : Valid M d) (h : CoreEq M c d) :
    CoreEq M (M.step O c) (M.step O d) := by
  have hread : readBits c.query c.qhi = readBits d.query d.qhi := by
    have hq := hc.query
    rw [h.query] at hq
    rw [h.query]
    exact hq.readBits_eq hd.query
  unfold step
  simp only [h.state, h.work, h.wh, h.qh]
  rw [hread]
  simp only [h.query]
  split
  · exact h
  · split <;> constructor <;> rfl

 theorem valid_iterate (M : OTM) (O : Oracle) (c : M.Cfg) (t : ℕ) (hc : Valid M c) :
    Valid M ((M.step O)^[t] c) := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [Function.iterate_succ_apply']; exact valid_step M O _ ih

 theorem coreEq_iterate (M : OTM) (O : Oracle) (c d : M.Cfg) (t : ℕ)
    (hc : Valid M c) (hd : Valid M d) (h : CoreEq M c d) :
    CoreEq M ((M.step O)^[t] c) ((M.step O)^[t] d) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact coreEq_step M O _ _ (valid_iterate M O c t hc) (valid_iterate M O d t hd) ih

 theorem coreEq_readBits_work (M : OTM) (c d : M.Cfg)
    (hc : Valid M c) (hd : Valid M d) (h : CoreEq M c d) :
    readBits c.work c.whi = readBits d.work d.whi := by
  have hw := hc.work
  rw [h.work] at hw ⊢
  exact hw.readBits_eq hd.work

 theorem result_of_coreEq (M : OTM) (O : Oracle) (x y : List Bool) (s t : ℕ)
    (h : CoreEq M (M.runCfg O x s) (M.runCfg O y t)) : M.result O x s = M.result O y t := by
  unfold result
  dsimp only
  rw [h.state]

 theorem output_of_coreEq (M : OTM) (O : Oracle) (x y : List Bool) (s t : ℕ)
    (h : CoreEq M (M.runCfg O x s) (M.runCfg O y t)) : M.output O x s = M.output O y t :=
  coreEq_readBits_work M _ _ (valid_runCfg M O x s) (valid_runCfg M O y t) h

end QAdvFew.PoQOracle.OTM
end

section
set_option autoImplicit false
namespace QAdvFew.PoQOracle.OTM

structure Simulation (M N : OTM) where
  states : Fin (M.k + 6) ↪ Fin (N.k + 6)
  symbols : Fin (M.g + 3) ↪ Fin (N.g + 3)
  accept : states 1 = 1
  reject : states 2 = 2
  queryState : states 3 = 3
  yes : states 4 = 4
  no : states 5 = 5
  blank : symbols 0 = 0
  bitFalse : symbols 1 = 1
  bitTrue : symbols 2 = 2
  transition : ∀ q a b,
    N.δ (states q) (symbols a) (symbols b) =
      let d := M.δ q a b
      (states d.1, symbols d.2.1, d.2.2.1, symbols d.2.2.2.1, d.2.2.2.2)

namespace Simulation
variable {M N : OTM} (E : Simulation M N)

private theorem state_accept (q : Fin (M.k + 6)) : E.states q = 1 ↔ q = 1 := by
  rw [← E.accept, E.states.injective.eq_iff]
private theorem state_reject (q : Fin (M.k + 6)) : E.states q = 2 ↔ q = 2 := by
  rw [← E.reject, E.states.injective.eq_iff]
private theorem state_query (q : Fin (M.k + 6)) : E.states q = 3 ↔ q = 3 := by
  rw [← E.queryState, E.states.injective.eq_iff]

 theorem bitOf_symbols (a : Fin (M.g + 3)) : bitOf (E.symbols a) = bitOf a := by
  have h1 : E.symbols a = 1 ↔ a = 1 := by rw [← E.bitFalse, E.symbols.injective.eq_iff]
  have h2 : E.symbols a = 2 ↔ a = 2 := by rw [← E.bitTrue, E.symbols.injective.eq_iff]
  simp only [bitOf, h1, h2]

 theorem readBits_symbols (tape : ℤ → Fin (M.g + 3)) (hi : ℤ) :
    readBits (fun i => E.symbols (tape i)) hi = readBits tape hi := by
  unfold readBits
  simp only [E.bitOf_symbols]

 def cfg (c : M.Cfg) : N.Cfg where
  state := E.states c.state
  work := fun i => E.symbols (c.work i)
  wh := c.wh
  query := fun i => E.symbols (c.query i)
  qh := c.qh
  wlo := c.wlo
  whi := c.whi
  qlo := c.qlo
  qhi := c.qhi

private theorem symbols_update (tape : ℤ → Fin (M.g + 3)) (pos : ℤ) (a : Fin (M.g + 3)) :
    (fun i => E.symbols (Function.update tape pos a i)) =
      Function.update (fun i => E.symbols (tape i)) pos (E.symbols a) := by
  funext i
  by_cases h : i = pos <;> simp [Function.update, h]

 theorem cfg_step (O : Oracle) (c : M.Cfg) : E.cfg (M.step O c) = N.step O (E.cfg c) := by
  dsimp only [step, cfg]
  simp only [E.state_accept, E.state_reject, E.state_query, E.readBits_symbols]
  by_cases hh : c.state = 1 ∨ c.state = 2
  · simp only [if_pos hh]
  · simp only [if_neg hh]
    by_cases hq : c.state = 3
    · simp only [if_pos hq]
      split <;> simp only [E.yes, E.no]
    · simp only [if_neg hq, E.transition, E.symbols_update]

 theorem cfg_iterate (O : Oracle) (c : M.Cfg) (t : ℕ) :
    E.cfg ((M.step O)^[t] c) = (N.step O)^[t] (E.cfg c) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', E.cfg_step, ih]

 theorem cfg_init (x : List Bool) (hstart : E.states 0 = 0) : E.cfg (M.init x) = N.init x := by
  have hsym : ∀ b, E.symbols (symOf M.g b) = symOf N.g b := by
    intro b
    cases b <;> simp only [symOf, Bool.false_eq_true, ↓reduceIte, E.bitFalse, E.bitTrue]
  dsimp only [cfg, init]
  simp only [hstart, E.blank]
  congr 1
  funext i
  split <;> simp only [hsym, E.blank]

 theorem runCfg (O : Oracle) (x : List Bool) (t : ℕ) (hstart : E.states 0 = 0) :
    E.cfg (M.runCfg O x t) = N.runCfg O x t := by
  rw [OTM.runCfg, E.cfg_iterate, E.cfg_init x hstart]
  rfl

 theorem result (O : Oracle) (x : List Bool) (t : ℕ) (hstart : E.states 0 = 0) :
    N.result O x t = M.result O x t := by
  unfold OTM.result
  rw [← E.runCfg O x t hstart]
  dsimp only [cfg]
  simp only [E.state_accept, E.state_reject]

 theorem output (O : Oracle) (x : List Bool) (t : ℕ) (hstart : E.states 0 = 0) :
    N.output O x t = M.output O x t := by
  unfold OTM.output
  rw [← E.runCfg O x t hstart]
  exact E.readBits_symbols _ _

 theorem runCfg_after_prefix (O : Oracle) (x y : List Bool) (s t : ℕ)
    (hprefix : N.runCfg O x s = E.cfg (M.init y)) :
    N.runCfg O x (s + t) = E.cfg (M.runCfg O y t) := by
  unfold OTM.runCfg at *
  rw [Nat.add_comm s t, Function.iterate_add_apply, hprefix, ← E.cfg_iterate]

 theorem result_after_prefix (O : Oracle) (x y : List Bool) (s t : ℕ)
    (hprefix : N.runCfg O x s = E.cfg (M.init y)) :
    N.result O x (s + t) = M.result O y t := by
  unfold OTM.result
  rw [E.runCfg_after_prefix O x y s t hprefix]
  dsimp only [cfg]
  simp only [E.state_accept, E.state_reject]

 theorem output_after_prefix (O : Oracle) (x y : List Bool) (s t : ℕ)
    (hprefix : N.runCfg O x s = E.cfg (M.init y)) :
    N.output O x (s + t) = M.output O y t := by
  unfold OTM.output
  rw [E.runCfg_after_prefix O x y s t hprefix]
  exact E.readBits_symbols _ _

 theorem cfg_valid (c : M.Cfg) (h : Valid M c) : Valid N (E.cfg c) := by
  constructor
  · refine ⟨h.work.lo_head, h.work.head_hi, h.work.lo_zero, h.work.zero_hi, ?_⟩
    intro i hi
    change E.symbols (c.work i) = 0
    rw [h.work.outside i hi, E.blank]
  · refine ⟨h.query.lo_head, h.query.head_hi, h.query.lo_zero, h.query.zero_hi, ?_⟩
    intro i hi
    change E.symbols (c.query i) = 0
    rw [h.query.outside i hi, E.blank]

 theorem core_after_prefix (O : Oracle) (x y : List Bool) (s t : ℕ)
    (hprefix : CoreEq N (N.runCfg O x s) (E.cfg (M.init y))) :
    CoreEq N (N.runCfg O x (s + t)) (E.cfg (M.runCfg O y t)) := by
  have hrun : N.runCfg O x (s + t) = (N.step O)^[t] (N.runCfg O x s) := by
    unfold OTM.runCfg
    rw [Nat.add_comm s t, Function.iterate_add_apply]
  rw [hrun]
  change CoreEq N ((N.step O)^[t] (N.runCfg O x s)) (E.cfg ((M.step O)^[t] (M.init y)))
  rw [E.cfg_iterate]
  exact coreEq_iterate N O _ _ t (valid_runCfg N O x s) (E.cfg_valid _ (valid_init M y)) hprefix

 theorem result_after_core_prefix (O : Oracle) (x y : List Bool) (s t : ℕ)
    (hprefix : CoreEq N (N.runCfg O x s) (E.cfg (M.init y))) :
    N.result O x (s + t) = M.result O y t := by
  have hcore := E.core_after_prefix O x y s t hprefix
  unfold OTM.result
  dsimp only
  rw [hcore.state]
  dsimp only [cfg]
  simp only [E.state_accept, E.state_reject]

 theorem output_after_core_prefix (O : Oracle) (x y : List Bool) (s t : ℕ)
    (hprefix : CoreEq N (N.runCfg O x s) (E.cfg (M.init y))) :
    N.output O x (s + t) = M.output O y t := by
  have hcore := E.core_after_prefix O x y s t hprefix
  unfold OTM.output
  calc
    readBits (N.runCfg O x (s + t)).work (N.runCfg O x (s + t)).whi =
        readBits (E.cfg (M.runCfg O y t)).work (E.cfg (M.runCfg O y t)).whi :=
      coreEq_readBits_work N _ _ (valid_runCfg N O x (s + t))
        (E.cfg_valid _ (valid_runCfg M O y t)) hcore
    _ = _ := E.readBits_symbols _ _

end Simulation
end QAdvFew.PoQOracle.OTM
end

section
set_option autoImplicit false
namespace QAdvFew.PoQOracle.OTM
namespace Precheck


def state (M : OTM) (D : DFA) (q : Fin (M.k + 6)) : Fin ((M.k + D.size + 2) + 6) :=
  ⟨if q.val = 0 then M.k + 6 else q.val, by split <;> omega⟩

def symbol (M : OTM) (a : Fin (M.g + 3)) : Fin ((M.g + 2) + 3) := ⟨a.val, by omega⟩

def markFalse (M : OTM) : Fin ((M.g + 2) + 3) := ⟨M.g + 3, by omega⟩
def markTrue (M : OTM) : Fin ((M.g + 2) + 3) := ⟨M.g + 4, by omega⟩

def scan (M : OTM) (D : DFA) (s : Fin D.size) : Fin ((M.k + D.size + 2) + 6) :=
  ⟨M.k + 7 + s.val, by omega⟩
def reset (M : OTM) (D : DFA) : Fin ((M.k + D.size + 2) + 6) :=
  ⟨M.k + 7 + D.size, by omega⟩

def decodeState (M : OTM) (D : DFA) (q : Fin ((M.k + D.size + 2) + 6)) : Fin (M.k + 6) :=
  if h : q.val < M.k + 6 then ⟨q.val, h⟩ else 0

def decodeSymbol (M : OTM) (a : Fin ((M.g + 2) + 3)) : Fin (M.g + 3) :=
  if h : a.val < M.g + 3 then ⟨a.val, h⟩ else 0

 abbrev machine (M : OTM) (D : DFA) : OTM where
  k := M.k + D.size + 2
  g := M.g + 2
  δ := fun q a b =>
    if hstart : q.val = 0 then
      if a = 1 then (scan M D (D.next D.start false), markFalse M, 2, b, 1)
      else if a = 2 then (scan M D (D.next D.start true), markTrue M, 2, b, 1)
      else (if D.accept D.start then state M D 0 else 2, a, 1, b, 1)
    else if hsim : q.val ≤ M.k + 6 then
      let d := M.δ (decodeState M D q) (decodeSymbol M a) (decodeSymbol M b)
      (state M D d.1, symbol M d.2.1, d.2.2.1, symbol M d.2.2.2.1, d.2.2.2.2)
    else if hs : q.val < M.k + 7 + D.size then
      let s : Fin D.size := ⟨q.val - (M.k + 7), by omega⟩
      if a = 1 then (scan M D (D.next s false), a, 2, b, 1)
      else if a = 2 then (scan M D (D.next s true), a, 2, b, 1)
      else (if D.accept s then reset M D else 2, a, if D.accept s then 0 else 1, b, 1)
    else
      if a = markFalse M then (state M D 0, 1, 1, b, 1)
      else if a = markTrue M then (state M D 0, 2, 1, b, 1)
      else (reset M D, a, 0, b, 1)

 theorem state_injective (M : OTM) (D : DFA) : Function.Injective (state M D) := by
  intro q r heq
  have hval := congrArg Fin.val heq
  dsimp only [state] at hval
  apply Fin.ext
  split at hval <;> split at hval <;> omega

 theorem symbol_injective (M : OTM) : Function.Injective (symbol M) := by
  intro a b h
  have hv := congrArg (fun c : Fin ((M.g + 2) + 3) => c.val) h
  exact Fin.ext hv

 theorem decode_state (M : OTM) (D : DFA) (q : Fin (M.k + 6)) :
    decodeState M D (state M D q) = q := by
  unfold decodeState state
  by_cases hq : q.val = 0
  · apply Fin.ext
    simp [hq]
  · simp only [hq, ↓reduceIte, q.isLt, ↓reduceDIte]

 theorem decode_symbol (M : OTM) (a : Fin (M.g + 3)) : decodeSymbol M (symbol M a) = a := by
  unfold decodeSymbol symbol
  simp only [a.isLt, ↓reduceDIte]

private theorem state_number (M : OTM) (D : DFA) (n : ℕ) (hn : 0 < n) (hn6 : n < 6) :
    state M D ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
  apply Fin.ext
  simp [state, Nat.ne_of_gt hn]

private theorem symbol_number (M : OTM) (n : ℕ) (hn : n < 3) :
    symbol M ⟨n, by omega⟩ = ⟨n, by omega⟩ := rfl

 theorem delta_state (M : OTM) (D : DFA) (q : Fin (M.k + 6)) (a b : Fin (M.g + 3)) :
    (machine M D).δ (state M D q) (symbol M a) (symbol M b) =
      let d := M.δ q a b
      (state M D d.1, symbol M d.2.1, d.2.2.1, symbol M d.2.2.2.1, d.2.2.2.2) := by
  have hpos : (state M D q).val ≠ 0 := by dsimp [state]; split <;> omega
  have hle : (state M D q).val ≤ M.k + 6 := by dsimp [state]; split <;> omega
  dsimp only [machine]
  rw [dif_neg hpos, dif_pos hle]
  simp only [decode_state, decode_symbol]

 def simulation (M : OTM) (D : DFA) : Simulation M (machine M D) where
  states := ⟨state M D, state_injective M D⟩
  symbols := ⟨symbol M, symbol_injective M⟩
  accept := by
    change state M D (1 : Fin (M.k + 6)) = (1 : Fin ((M.k + D.size + 2) + 6))
    apply Fin.ext
    simp (disch := omega) [state, Nat.mod_eq_of_lt]
  reject := by
    change state M D (2 : Fin (M.k + 6)) = (2 : Fin ((M.k + D.size + 2) + 6))
    apply Fin.ext
    simp (disch := omega) [state, Nat.mod_eq_of_lt]
  queryState := by
    change state M D (3 : Fin (M.k + 6)) = (3 : Fin ((M.k + D.size + 2) + 6))
    apply Fin.ext
    simp (disch := omega) [state, Nat.mod_eq_of_lt]
  yes := by
    change state M D (4 : Fin (M.k + 6)) = (4 : Fin ((M.k + D.size + 2) + 6))
    apply Fin.ext
    simp (disch := omega) [state, Nat.mod_eq_of_lt]
  no := by
    change state M D (5 : Fin (M.k + 6)) = (5 : Fin ((M.k + D.size + 2) + 6))
    apply Fin.ext
    simp (disch := omega) [state, Nat.mod_eq_of_lt]
  blank := by apply Fin.ext; rfl
  bitFalse := by
    change symbol M (1 : Fin (M.g + 3)) = (1 : Fin ((M.g + 2) + 3))
    apply Fin.ext
    simp (disch := omega) [symbol, Nat.mod_eq_of_lt]
  bitTrue := by
    change symbol M (2 : Fin (M.g + 3)) = (2 : Fin ((M.g + 2) + 3))
    apply Fin.ext
    simp (disch := omega) [symbol, Nat.mod_eq_of_lt]
  transition := by
    intro q a b
    exact delta_state M D q a b

private theorem scan_zero_ne (M : OTM) (D : DFA) (s : Fin D.size) :
    (scan M D s).val ≠ 0 := by dsimp [scan]; omega
private theorem scan_not_sim (M : OTM) (D : DFA) (s : Fin D.size) :
    ¬ (scan M D s).val ≤ M.k + 6 := by dsimp [scan]; omega
private theorem scan_in_range (M : OTM) (D : DFA) (s : Fin D.size) :
    (scan M D s).val < M.k + 7 + D.size := by dsimp [scan]; omega

 theorem delta_scan_bit (M : OTM) (D : DFA) (s : Fin D.size) (b : Bool)
    (c : Fin ((M.g + 2) + 3)) :
    (machine M D).δ (scan M D s) (symOf (M.g + 2) b) c =
      (scan M D (D.next s b), symOf (M.g + 2) b, 2, c, 1) := by
  dsimp only [machine]
  rw [dif_neg (scan_zero_ne M D s), dif_neg (scan_not_sim M D s), dif_pos (scan_in_range M D s)]
  have heq : (⟨(scan M D s).val - (M.k + 7), by have := scan_in_range M D s; dsimp [scan] at *; omega⟩ : Fin D.size) = s := by
    apply Fin.ext
    dsimp [scan]
    omega
  rw [heq]
  cases b <;> simp (disch := omega) [symOf, Fin.ext_iff, Nat.mod_eq_of_lt]

 theorem delta_scan_end (M : OTM) (D : DFA) (s : Fin D.size)
    (c : Fin ((M.g + 2) + 3)) :
    (machine M D).δ (scan M D s) 0 c =
      (if D.accept s then reset M D else 2, 0, if D.accept s then 0 else 1, c, 1) := by
  dsimp only [machine]
  rw [dif_neg (scan_zero_ne M D s), dif_neg (scan_not_sim M D s), dif_pos (scan_in_range M D s)]
  have heq : (⟨(scan M D s).val - (M.k + 7), by have := scan_in_range M D s; dsimp [scan] at *; omega⟩ : Fin D.size) = s := by
    apply Fin.ext
    dsimp [scan]
    omega
  rw [heq]
  simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]

 theorem delta_start_bit (M : OTM) (D : DFA) (b : Bool)
    (c : Fin ((M.g + 2) + 3)) :
    (machine M D).δ 0 (symOf (M.g + 2) b) c =
      (scan M D (D.next D.start b), if b then markTrue M else markFalse M, 2, c, 1) := by
  dsimp only [machine]
  simp only [Fin.val_zero, dif_pos rfl]
  cases b <;> simp (disch := omega) [symOf, Fin.ext_iff, Nat.mod_eq_of_lt]

 theorem delta_start_empty (M : OTM) (D : DFA) (c : Fin ((M.g + 2) + 3)) :
    (machine M D).δ 0 0 c = (if D.accept D.start then state M D 0 else 2, 0, 1, c, 1) := by
  dsimp only [machine]
  simp only [Fin.val_zero, dif_pos rfl]
  simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]

 theorem delta_reset_bit (M : OTM) (D : DFA) (b : Bool)
    (c : Fin ((M.g + 2) + 3)) :
    (machine M D).δ (reset M D) (symOf (M.g + 2) b) c =
      (reset M D, symOf (M.g + 2) b, 0, c, 1) := by
  have h0 : (reset M D).val ≠ 0 := by dsimp [reset]; omega
  have h1 : ¬ (reset M D).val ≤ M.k + 6 := by dsimp [reset]; omega
  have h2 : ¬ (reset M D).val < M.k + 7 + D.size := by dsimp [reset]; omega
  dsimp only [machine]
  rw [dif_neg h0, dif_neg h1, dif_neg h2]
  cases b <;> simp (disch := omega) [symOf, markFalse, markTrue, Fin.ext_iff, Nat.mod_eq_of_lt]

 theorem delta_reset_marker (M : OTM) (D : DFA) (b : Bool)
    (c : Fin ((M.g + 2) + 3)) :
    (machine M D).δ (reset M D) (if b then markTrue M else markFalse M) c =
      (state M D 0, symOf (M.g + 2) b, 1, c, 1) := by
  have h0 : (reset M D).val ≠ 0 := by dsimp [reset]; omega
  have h1 : ¬ (reset M D).val ≤ M.k + 6 := by dsimp [reset]; omega
  have h2 : ¬ (reset M D).val < M.k + 7 + D.size := by dsimp [reset]; omega
  dsimp only [machine]
  rw [dif_neg h0, dif_neg h1, dif_neg h2]
  cases b <;> simp (disch := omega) [symOf, markFalse, markTrue, Fin.ext_iff, Nat.mod_eq_of_lt]

def markedCfg (M : OTM) (D : DFA) (x : List Bool) (first : Bool)
    (q : Fin ((M.k + D.size + 2) + 6)) (head : ℕ) : (machine M D).Cfg :=
  { (machine M D).init x with
    state := q
    work := Function.update ((machine M D).init x).work 0
      (if first then markTrue M else markFalse M)
    wh := head }

private theorem marked_read (M : OTM) (D : DFA) (x : List Bool) (first : Bool)
    (q : Fin ((M.k + D.size + 2) + 6)) (t : ℕ) (ht : 0 < t) (htx : t < x.length) :
    (markedCfg M D x first q t).work (t : ℤ) = symOf (M.g + 2) (x.getD t false) := by
  dsimp only [markedCfg]
  rw [Function.update_of_ne (by omega)]
  have hti : (t : ℤ) < x.length := by exact_mod_cast htx
  simp only [init, Int.natCast_nonneg, hti, and_self, if_true, Int.toNat_natCast]

private theorem state_small_ne_scan (M : OTM) (D : DFA) (s : Fin D.size) (n : ℕ) (hn : n < 6) :
    scan M D s ≠ (⟨n, by omega⟩ : Fin ((M.k + D.size + 2) + 6)) := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [scan] at hv
  omega

theorem normal_step (N : OTM) (O : Oracle) (c : N.Cfg)
    (hh : ¬ (c.state = 1 ∨ c.state = 2)) (hq : c.state ≠ 3)
    (q : Fin (N.k + 6)) (a b : Fin (N.g + 3)) (m m' : Fin 3)
    (hd : N.δ c.state (c.work c.wh) (c.query c.qh) = (q, a, m, b, m')) :
    N.step O c =
      { state := q
        work := Function.update c.work c.wh a
        wh := c.wh + (m.val : ℤ) - 1
        query := Function.update c.query c.qh b
        qh := c.qh + (m'.val : ℤ) - 1
        wlo := min c.wlo (c.wh + (m.val : ℤ) - 1)
        whi := max c.whi (c.wh + (m.val : ℤ) - 1)
        qlo := min c.qlo (c.qh + (m'.val : ℤ) - 1)
        qhi := max c.qhi (c.qh + (m'.val : ℤ) - 1) } := by
  unfold step
  rw [if_neg hh, if_neg hq]
  dsimp only
  rw [hd]

 theorem step_marked_scan (M : OTM) (D : DFA) (O : Oracle) (x : List Bool) (first : Bool)
    (s : Fin D.size) (t : ℕ) (ht : 0 < t) (htx : t < x.length) :
    (machine M D).step O (markedCfg M D x first (scan M D s) t) =
      markedCfg M D x first (scan M D (D.next s (x.getD t false))) (t + 1) := by
  have hread := marked_read M D x first (scan M D s) t ht htx
  have hh : ¬ (scan M D s = 1 ∨ scan M D s = 2) := by
    simp (disch := omega) [scan, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hq : scan M D s ≠ 3 := by
    simp (disch := omega) [scan, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hu : Function.update (markedCfg M D x first (scan M D s) t).work (t : ℤ)
      (symOf (M.g + 2) (x.getD t false)) = (markedCfg M D x first (scan M D s) t).work := by
    rw [← hread, Function.update_eq_self]
  have hd : (machine M D).δ (markedCfg M D x first (scan M D s) t).state
      ((markedCfg M D x first (scan M D s) t).work (markedCfg M D x first (scan M D s) t).wh)
      ((markedCfg M D x first (scan M D s) t).query (markedCfg M D x first (scan M D s) t).qh) =
      (scan M D (D.next s (x.getD t false)), symOf (M.g + 2) (x.getD t false), 2, 0, 1) := by
    change (machine M D).δ (scan M D s) ((markedCfg M D x first (scan M D s) t).work (t : ℤ)) 0 = _
    rw [hread, delta_scan_bit]
  rw [normal_step _ _ _ hh hq _ _ _ _ _ hd]
  dsimp only [markedCfg] at hu ⊢
  rw [hu]
  simp (disch := omega) [init, min_eq_left, max_eq_left, Function.update_eq_self] <;> omega

 theorem step_initial_nonempty (M : OTM) (D : DFA) (O : Oracle) (b : Bool) (xs : List Bool) :
    (machine M D).step O ((machine M D).init (b :: xs)) =
      markedCfg M D (b :: xs) b (scan M D (D.next D.start b)) 1 := by
  have hh : ¬ (((machine M D).init (b :: xs)).state = 1 ∨ ((machine M D).init (b :: xs)).state = 2) := by
    change ¬ ((0 : Fin ((M.k + D.size + 2) + 6)) = 1 ∨ 0 = 2)
    simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]
  have hq : ((machine M D).init (b :: xs)).state ≠ 3 := by
    change (0 : Fin ((M.k + D.size + 2) + 6)) ≠ 3
    simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]
  have hread : ((machine M D).init (b :: xs)).work 0 = symOf (M.g + 2) b := by
    simp [init]
  have hd : (machine M D).δ ((machine M D).init (b :: xs)).state
      (((machine M D).init (b :: xs)).work ((machine M D).init (b :: xs)).wh)
      (((machine M D).init (b :: xs)).query ((machine M D).init (b :: xs)).qh) =
      (scan M D (D.next D.start b), if b then markTrue M else markFalse M, 2, 0, 1) := by
    change (machine M D).δ 0 (((machine M D).init (b :: xs)).work 0) 0 = _
    rw [hread, delta_start_bit]
  rw [normal_step _ _ _ hh hq _ _ _ _ _ hd]
  simp (disch := omega) [markedCfg, init, min_eq_left, max_eq_left, Function.update_eq_self]

 theorem scan_run_nonempty (M : OTM) (D : DFA) (O : Oracle) (b : Bool) (xs : List Bool)
    (t : ℕ) (ht : 0 < t) (htlen : t ≤ (b :: xs).length) :
    (machine M D).runCfg O (b :: xs) t =
      markedCfg M D (b :: xs) b (scan M D (((b :: xs).take t).foldl D.next D.start)) t := by
  revert ht htlen
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht htlen
    by_cases ht0 : t = 0
    · subst t
      change (machine M D).step O ((machine M D).init (b :: xs)) = _
      simpa using step_initial_nonempty M D O b xs
    · have htp : 0 < t := by omega
      have htl : t < (b :: xs).length := by omega
      have hfold : (((b :: xs).take (t + 1)).foldl D.next D.start) =
          D.next (((b :: xs).take t).foldl D.next D.start) ((b :: xs).getD t false) := by
        rw [List.take_succ_eq_append_getElem htl, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ htl]
      rw [hfold]
      rw [OTM.runCfg, Function.iterate_succ_apply']
      change (machine M D).step O ((machine M D).runCfg O (b :: xs) t) = _
      rw [ih htp (by omega)]
      exact step_marked_scan M D O (b :: xs) b _ t htp htl

private theorem marked_end (M : OTM) (D : DFA) (x : List Bool) (first : Bool)
    (q : Fin ((M.k + D.size + 2) + 6)) (hx : 0 < x.length) :
    (markedCfg M D x first q x.length).work (x.length : ℤ) = 0 := by
  dsimp only [markedCfg]
  rw [Function.update_of_ne (by omega)]
  simp [init]

 theorem step_scan_finish (M : OTM) (D : DFA) (O : Oracle) (x : List Bool) (first : Bool)
    (s : Fin D.size) (hx : 0 < x.length) (hacc : D.accept s = true) :
    (machine M D).step O (markedCfg M D x first (scan M D s) x.length) =
      markedCfg M D x first (reset M D) (x.length - 1) := by
  have hread := marked_end M D x first (scan M D s) hx
  have hh : ¬ (scan M D s = 1 ∨ scan M D s = 2) := by
    simp (disch := omega) [scan, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hq : scan M D s ≠ 3 := by
    simp (disch := omega) [scan, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hu : Function.update (markedCfg M D x first (scan M D s) x.length).work (x.length : ℤ) 0 =
      (markedCfg M D x first (scan M D s) x.length).work := by
    rw [← hread, Function.update_eq_self]
  have hd : (machine M D).δ (markedCfg M D x first (scan M D s) x.length).state
      ((markedCfg M D x first (scan M D s) x.length).work (markedCfg M D x first (scan M D s) x.length).wh)
      ((markedCfg M D x first (scan M D s) x.length).query (markedCfg M D x first (scan M D s) x.length).qh) =
      (reset M D, 0, 0, 0, 1) := by
    change (machine M D).δ (scan M D s) ((markedCfg M D x first (scan M D s) x.length).work (x.length : ℤ)) 0 = _
    rw [hread, delta_scan_end]
    simp [hacc]
  rw [normal_step _ _ _ hh hq _ _ _ _ _ hd]
  dsimp only [markedCfg] at hu ⊢
  rw [hu]
  simp (disch := omega) [init, min_eq_left, max_eq_left, Function.update_eq_self] <;> omega

 theorem step_reset_walk (M : OTM) (D : DFA) (O : Oracle) (x : List Bool) (first : Bool)
    (t : ℕ) (ht : 0 < t) (htx : t < x.length) :
    (machine M D).step O (markedCfg M D x first (reset M D) t) =
      markedCfg M D x first (reset M D) (t - 1) := by
  have hread := marked_read M D x first (reset M D) t ht htx
  have hh : ¬ (reset M D = 1 ∨ reset M D = 2) := by
    simp (disch := omega) [reset, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hq : reset M D ≠ 3 := by
    simp (disch := omega) [reset, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hu : Function.update (markedCfg M D x first (reset M D) t).work (t : ℤ)
      (symOf (M.g + 2) (x.getD t false)) = (markedCfg M D x first (reset M D) t).work := by
    rw [← hread, Function.update_eq_self]
  have hd : (machine M D).δ (markedCfg M D x first (reset M D) t).state
      ((markedCfg M D x first (reset M D) t).work (markedCfg M D x first (reset M D) t).wh)
      ((markedCfg M D x first (reset M D) t).query (markedCfg M D x first (reset M D) t).qh) =
      (reset M D, symOf (M.g + 2) (x.getD t false), 0, 0, 1) := by
    change (machine M D).δ (reset M D) ((markedCfg M D x first (reset M D) t).work (t : ℤ)) 0 = _
    rw [hread, delta_reset_bit]
  rw [normal_step _ _ _ hh hq _ _ _ _ _ hd]
  dsimp only [markedCfg] at hu ⊢
  rw [hu]
  simp (disch := omega) [init, min_eq_left, max_eq_left, Function.update_eq_self] <;> omega

 theorem step_restore (M : OTM) (D : DFA) (O : Oracle) (b : Bool) (xs : List Bool) :
    (machine M D).step O (markedCfg M D (b :: xs) b (reset M D) 0) =
      { (machine M D).init (b :: xs) with state := state M D 0 } := by
  have hh : ¬ (reset M D = 1 ∨ reset M D = 2) := by
    simp (disch := omega) [reset, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hq : reset M D ≠ 3 := by
    simp (disch := omega) [reset, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hfirst : ((machine M D).init (b :: xs)).work 0 = symOf (M.g + 2) b := by simp [init]
  have hu : Function.update (markedCfg M D (b :: xs) b (reset M D) 0).work 0 (symOf (M.g + 2) b) =
      ((machine M D).init (b :: xs)).work := by
    dsimp only [markedCfg]
    rw [Function.update_idem, ← hfirst, Function.update_eq_self]
  have hd : (machine M D).δ (markedCfg M D (b :: xs) b (reset M D) 0).state
      ((markedCfg M D (b :: xs) b (reset M D) 0).work (markedCfg M D (b :: xs) b (reset M D) 0).wh)
      ((markedCfg M D (b :: xs) b (reset M D) 0).query (markedCfg M D (b :: xs) b (reset M D) 0).qh) =
      (state M D 0, symOf (M.g + 2) b, 1, 0, 1) := by
    change (machine M D).δ (reset M D) (Function.update ((machine M D).init (b :: xs)).work (0 : ℤ) (if b then markTrue M else markFalse M) (0 : ℤ)) 0 = _
    rw [Function.update_self, delta_reset_marker]
  rw [normal_step _ _ _ hh hq _ _ _ _ _ hd]
  dsimp only [markedCfg] at hu ⊢
  simp only [Nat.cast_zero]
  rw [hu]
  simp [init, Function.update_eq_self] <;> omega

 theorem core_initial_simulation (M : OTM) (D : DFA) (x : List Bool) :
    CoreEq (machine M D) ({ (machine M D).init x with state := state M D 0 })
      ((simulation M D).cfg (M.init x)) := by
  have hsym : ∀ b, symbol M (symOf M.g b) = symOf (M.g + 2) b := by
    intro b
    cases b <;> apply Fin.ext <;> simp (disch := omega) [symbol, symOf, Nat.mod_eq_of_lt]
  constructor
  · rfl
  · change ((machine M D).init x).work = fun i => symbol M ((M.init x).work i)
    funext i
    dsimp only [init]
    split
    · exact (hsym _).symm
    · rfl
  · rfl
  · change (fun _ : ℤ => (0 : Fin ((M.g + 2) + 3))) = fun i : ℤ => symbol M ((M.init x).query i)
    rfl
  · rfl

 theorem reset_run_nonempty (M : OTM) (D : DFA) (O : Oracle) (b : Bool) (xs : List Bool)
    (hacc : D.accept (D.run (b :: xs)) = true) (j : ℕ) (hj : j ≤ (b :: xs).length - 1) :
    (machine M D).runCfg O (b :: xs) ((b :: xs).length + 1 + j) =
      markedCfg M D (b :: xs) b (reset M D) ((b :: xs).length - 1 - j) := by
  revert hj
  induction j with
  | zero =>
    intro hj
    simp only [Nat.add_zero, Nat.sub_zero]
    rw [OTM.runCfg, Function.iterate_succ_apply']
    change (machine M D).step O ((machine M D).runCfg O (b :: xs) (b :: xs).length) = _
    rw [scan_run_nonempty M D O b xs _ (by simp) (by rfl)]
    simp only [List.take_length]
    exact step_scan_finish M D O (b :: xs) b _ (by simp) hacc
  | succ j ih =>
    intro hj
    rw [show (b :: xs).length + 1 + (j + 1) = ((b :: xs).length + 1 + j) + 1 by omega]
    rw [OTM.runCfg, Function.iterate_succ_apply']
    change (machine M D).step O ((machine M D).runCfg O (b :: xs) ((b :: xs).length + 1 + j)) = _
    rw [ih (by omega)]
    rw [step_reset_walk M D O (b :: xs) b _ (by omega) (by omega)]
    congr 1 <;> omega

 theorem core_prefix_nonempty (M : OTM) (D : DFA) (O : Oracle) (b : Bool) (xs : List Bool)
    (hacc : D.accept (D.run (b :: xs)) = true) :
    CoreEq (machine M D) ((machine M D).runCfg O (b :: xs) (2 * (b :: xs).length + 1))
      ((simulation M D).cfg (M.init (b :: xs))) := by
  have hreset := reset_run_nonempty M D O b xs hacc ((b :: xs).length - 1) (by rfl)
  have htime : (b :: xs).length + 1 + ((b :: xs).length - 1) = 2 * (b :: xs).length := by simp; omega
  rw [htime, Nat.sub_self] at hreset
  rw [OTM.runCfg, Function.iterate_succ_apply']
  change CoreEq (machine M D) ((machine M D).step O ((machine M D).runCfg O (b :: xs) (2 * (b :: xs).length))) _
  rw [hreset, step_restore]
  exact core_initial_simulation M D (b :: xs)

 theorem step_initial_empty (M : OTM) (D : DFA) (O : Oracle) (hacc : D.accept D.start = true) :
    (machine M D).step O ((machine M D).init []) =
      { (machine M D).init [] with state := state M D 0 } := by
  have hh : ¬ (((machine M D).init []).state = 1 ∨ ((machine M D).init []).state = 2) := by
    change ¬ ((0 : Fin ((M.k + D.size + 2) + 6)) = 1 ∨ 0 = 2)
    simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]
  have hq : ((machine M D).init []).state ≠ 3 := by
    change (0 : Fin ((M.k + D.size + 2) + 6)) ≠ 3
    simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]
  have hd : (machine M D).δ ((machine M D).init []).state
      (((machine M D).init []).work ((machine M D).init []).wh)
      (((machine M D).init []).query ((machine M D).init []).qh) =
      (state M D 0, 0, 1, 0, 1) := by
    change (machine M D).δ 0 0 0 = _
    rw [delta_start_empty]
    simp [hacc]
  rw [normal_step _ _ _ hh hq _ _ _ _ _ hd]
  simp [init, Function.update_eq_self]

 theorem core_prefix (M : OTM) (D : DFA) (O : Oracle) (x : List Bool)
    (hacc : D.accept (D.run x) = true) :
    CoreEq (machine M D) ((machine M D).runCfg O x (2 * x.length + 1))
      ((simulation M D).cfg (M.init x)) := by
  cases x with
  | nil =>
    change CoreEq (machine M D) ((machine M D).step O ((machine M D).init [])) _
    rw [step_initial_empty M D O hacc]
    exact core_initial_simulation M D []
  | cons b xs => exact core_prefix_nonempty M D O b xs hacc

 theorem result_accept (M : OTM) (D : DFA) (O : Oracle) (x : List Bool) (t : ℕ)
    (hacc : D.accept (D.run x) = true) :
    (machine M D).result O x (2 * x.length + 1 + t) = M.result O x t :=
  (simulation M D).result_after_core_prefix O x x _ t (core_prefix M D O x hacc)

 theorem step_scan_reject (M : OTM) (D : DFA) (O : Oracle) (x : List Bool) (first : Bool)
    (s : Fin D.size) (hx : 0 < x.length) (hacc : D.accept s = false) :
    ((machine M D).step O (markedCfg M D x first (scan M D s) x.length)).state = 2 := by
  have hread := marked_end M D x first (scan M D s) hx
  have hh : ¬ (scan M D s = 1 ∨ scan M D s = 2) := by
    simp (disch := omega) [scan, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hq : scan M D s ≠ 3 := by
    simp (disch := omega) [scan, Fin.ext_iff, Nat.mod_eq_of_lt] <;> omega
  have hd : (machine M D).δ (markedCfg M D x first (scan M D s) x.length).state
      ((markedCfg M D x first (scan M D s) x.length).work (markedCfg M D x first (scan M D s) x.length).wh)
      ((markedCfg M D x first (scan M D s) x.length).query (markedCfg M D x first (scan M D s) x.length).qh) =
      (2, 0, 1, 0, 1) := by
    change (machine M D).δ (scan M D s) ((markedCfg M D x first (scan M D s) x.length).work (x.length : ℤ)) 0 = _
    rw [hread, delta_scan_end]
    simp [hacc]
  rw [normal_step _ _ _ hh hq _ _ _ _ _ hd]

 theorem reject_state (M : OTM) (D : DFA) (O : Oracle) (x : List Bool)
    (hacc : D.accept (D.run x) = false) :
    ((machine M D).runCfg O x (x.length + 1)).state = 2 := by
  cases x with
  | nil =>
    change ((machine M D).step O ((machine M D).init [])).state = 2
    have hh : ¬ (((machine M D).init []).state = 1 ∨ ((machine M D).init []).state = 2) := by
      change ¬ ((0 : Fin ((M.k + D.size + 2) + 6)) = 1 ∨ 0 = 2)
      simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]
    have hq : ((machine M D).init []).state ≠ 3 := by
      change (0 : Fin ((M.k + D.size + 2) + 6)) ≠ 3
      simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]
    have hd : (machine M D).δ ((machine M D).init []).state
        (((machine M D).init []).work ((machine M D).init []).wh)
        (((machine M D).init []).query ((machine M D).init []).qh) = (2, 0, 1, 0, 1) := by
      change (machine M D).δ 0 0 0 = _
      rw [delta_start_empty]
      simp only [DFA.run, List.foldl_nil] at hacc
      simp [hacc]
    rw [normal_step _ _ _ hh hq _ _ _ _ _ hd]
  | cons b xs =>
    rw [OTM.runCfg, Function.iterate_succ_apply']
    change ((machine M D).step O ((machine M D).runCfg O (b :: xs) (b :: xs).length)).state = 2
    rw [scan_run_nonempty M D O b xs _ (by simp) (by rfl)]
    simp only [List.take_length]
    exact step_scan_reject M D O (b :: xs) b _ (by simp) hacc

 theorem result_reject (M : OTM) (D : DFA) (O : Oracle) (x : List Bool) (t : ℕ)
    (hacc : D.accept (D.run x) = false) :
    (machine M D).result O x (2 * x.length + 1 + t) = some false := by
  have hre : (machine M D).result O x (x.length + 1) = some false := by
    unfold result
    dsimp only
    rw [reject_state M D O x hacc]
    simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]
  have hhalt : ((machine M D).result O x (x.length + 1)).isSome := by rw [hre]; rfl
  rw [result_of_le (machine M D) O x (x.length + 1) _ hhalt (by omega), hre]

 theorem result_precheck (M : OTM) (D : DFA) (O : Oracle) (x : List Bool) (t : ℕ) :
    (machine M D).result O x (2 * x.length + 1 + t) =
      if D.accept (D.run x) then M.result O x t else some false := by
  cases hacc : D.accept (D.run x) with
  | false => simpa only [hacc, Bool.false_eq_true, if_false] using result_reject M D O x t hacc
  | true => simpa only [hacc, if_true] using result_accept M D O x t hacc

end Precheck
end QAdvFew.PoQOracle.OTM

namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle

 theorem delta_regular_restrict {i : ℕ} {L : Language} (hL : L ∈ Delta i)
    (D : OTM.Precheck.DFA) : L ∩ {x | D.accept (D.run x) = true} ∈ Delta i := by
  obtain ⟨O, M, clock, hO, htotal, hdec⟩ := hL
  let bound : Polynomial ℕ := (2 * Polynomial.X + 1) + clock
  have heval : ∀ n, bound.eval n = 2 * n + 1 + clock.eval n := by intro n; simp [bound]
  refine ⟨O, OTM.Precheck.machine M D, bound, hO, ?_, ?_⟩
  · intro s
    rw [heval, OTM.Precheck.result_precheck]
    split
    · exact htotal s
    · rfl
  · intro x
    rw [heval, OTM.Precheck.result_precheck]
    change (x ∈ L ∧ D.accept (D.run x) = true) ↔ _
    rw [hdec]
    cases hb : D.accept (D.run x) <;> simp

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeBinary
open Turing QAdvFew.PoQOracle

 def rightPos (x : List Bool) : Fin (x.length+2) := ⟨x.length+1, by omega⟩

 def encode (V : OTM) (x : List Bool) (c : V.Cfg) : Turing.Cfg (tracks V.g) Bool (State V.k) x :=
   cfg V x (resultState c.state) (rightPos x) c.work c.query c.wh c.qh (resultBit c.state).toList

 theorem encoded_work (V : OTM) (x : List Bool) (c : V.Cfg) :
     decode V.g (fun j => (encode V x c).workTapeSymbols (workSlot V.g j)) = c.work c.wh := by
   simp only [encode, work_read]
   exact decode_oneHot _ _

 theorem encoded_query (V : OTM) (x : List Bool) (c : V.Cfg) :
     decode V.g (fun j => (encode V x c).workTapeSymbols (querySlot V.g j)) = c.query c.qh := by
   simp only [encode, query_read]
   exact decode_oneHot _ _

 theorem encode_step (V : OTM) (x : List Bool) (c : V.Cfg) :
     (machine V).step (encode V x c) = encode V x (V.step (fun _ => false) c) := by
   by_cases h1 : c.state = 1
   · have hc : (encode V x c).state = none := by simp [encode, cfg, resultState, h1]
     rw [MultiTapeTM.step_of_halt hc]
     simp [OTM.step, h1]
   by_cases h2 : c.state = 2
   · have hc : (encode V x c).state = none := by simp [encode, cfg, resultState, h2]
     rw [MultiTapeTM.step_of_halt hc]
     simp [OTM.step, h2]
   have hstate : (encode V x c).state = some (.run c.state) := by simp [encode, cfg, resultState, h1, h2]
   have hbit : resultBit c.state = none := by simp [resultBit, h1, h2]
   rw [MultiTapeTM.step_of_state hstate]
   by_cases h3 : c.state = 3
   · have hn : V.step (fun _ => false) c = {c with state := 5} := by
       have hh : ¬ (c.state = 1 ∨ c.state = 2) := by simp [h1,h2]
       unfold OTM.step
       rw [if_neg hh, if_pos h3]
       rfl
     simp only [machine, MultiTapeTM.tr_ofTr, h3, ↓reduceIte]
     rw [encode, apply_moving, hn]
     simp (disch := omega) [encode, resultState, resultBit, cfg, hbit, h3, Fin.ext_iff, Nat.mod_eq_of_lt]
   · simp only [machine, MultiTapeTM.tr_ofTr, h3, ↓reduceIte, encoded_work, encoded_query]
     have hh : ¬ (c.state = 1 ∨ c.state = 2) := by simp [h1,h2]
     rw [OTM.Precheck.normal_step V (fun _ => false) c hh h3 _ _ _ _ _ rfl]
     simp only [encode, hbit, Option.toList_none]
     rw [apply_write]
     simp only [moveInputPos_zero, direction_cast, List.nil_append]
     let d := V.δ c.state (c.work c.wh) (c.query c.qh)
     change cfg V x (resultState d.1) (moveInputPos (rightPos x) (0 : SignType))
       (Function.update c.work c.wh d.2.1) (Function.update c.query c.qh d.2.2.2.1)
       (c.wh+((d.2.2.1.val : ℤ)-1)) (c.qh+((d.2.2.2.2.val : ℤ)-1)) (resultBit d.1).toList =
       cfg V x (resultState d.1) (rightPos x)
         (Function.update c.work c.wh d.2.1) (Function.update c.query c.qh d.2.2.2.1)
         (c.wh+(d.2.2.1.val : ℤ)-1) (c.qh+(d.2.2.2.2.val : ℤ)-1) (resultBit d.1).toList
     rw [moveInputPos_zero]
     congr 1 <;> omega

 theorem encode_iterate (V : OTM) (x : List Bool) (c : V.Cfg) (t : ℕ) :
     (machine V).step^[t] (encode V x c) = encode V x ((V.step (fun _ => false))^[t] c) := by
   induction t with
   | zero => rfl
   | succ t ih =>
     rw [Function.iterate_succ_apply', ih, encode_step, Function.iterate_succ_apply']

end StudentTeacher976.Adaptivity.NativeBinary
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM

 abbrev Body (M : OTM) := Fin (M.k+6) × List (Fin (M.g+3)) × ℕ × List (Fin (M.g+3)) × ℕ
 abbrev State (M : OTM) := ℕ × ℕ × Body M

 def bodyEnc (M : OTM) : Body M ↪ List Bool :=
   encPair (FiniteCodec.encFin (M.k+6))
     (encPair (encList (FiniteCodec.encFin (M.g+3)))
       (encPair encUnary (encPair (encList (FiniteCodec.encFin (M.g+3))) encUnary)))
 def stateEnc (M : OTM) : State M ↪ List Bool := encPair encUnary (encPair encUnary (bodyEnc M))

 noncomputable def bodyDecoder (M : OTM) : Decoder (bodyEnc M) :=
   (FiniteCodec.decoder (FiniteCodec.encFin (M.k+6))).pair
     (((FiniteCodec.decoder (FiniteCodec.encFin (M.g+3))).list).pair
       (Decoder.unary.pair (((FiniteCodec.decoder (FiniteCodec.encFin (M.g+3))).list).pair Decoder.unary)))
 noncomputable def stateDecoder (M : OTM) : Decoder (stateEnc M) :=
   Decoder.unary.pair (Decoder.unary.pair (bodyDecoder M))

 def encodeTape (M : OTM) (R : ℕ) (tape : ℤ → Fin (M.g+3)) : List (Fin (M.g+3)) :=
   (List.range (2*R+1)).map fun (j : ℕ) => tape ((j : ℤ)-R)

 @[simp] theorem length_encodeTape (M : OTM) (R : ℕ) (tape : ℤ → Fin (M.g+3)) :
     (encodeTape M R tape).length = 2*R+1 := by simp [encodeTape]

 def encodeBody (M : OTM) (R : ℕ) (c : M.Cfg) : Body M :=
   (c.state, encodeTape M R c.work, (c.wh+R).toNat, encodeTape M R c.query, (c.qh+R).toNat)

 theorem encodeTape_at (M : OTM) (R : ℕ) (tape : ℤ → Fin (M.g+3)) (z : ℤ)
     (hz : -(R : ℤ) ≤ z ∧ z ≤ R) :
     (encodeTape M R tape).getD (z+R).toNat 0 = tape z := by
   have hi : (z+R).toNat < 2*R+1 := by omega
   rw [List.getD_eq_getElem _ _ (by simpa using hi)]
   simp only [encodeTape, List.getElem_map, List.getElem_range]
   congr 1
   omega

 theorem encodeTape_update (M : OTM) (R : ℕ) (tape : ℤ → Fin (M.g+3)) (z : ℤ)
     (hz : -(R : ℤ) ≤ z ∧ z ≤ R) (a : Fin (M.g+3)) :
     encodeTape M R (Function.update tape z a) = (encodeTape M R tape).set (z+R).toNat a := by
   apply List.ext_getElem
   · simp
   · intro j hj hj'
     have hj0 : j < 2*R+1 := by simpa using hj
     simp only [encodeTape, List.getElem_map, List.getElem_range, List.getElem_set]
     by_cases he : (z+R).toNat = j
     · have he' : (j : ℤ)-R = z := by omega
       simp [he, he']
     · have he' : (j : ℤ)-R ≠ z := by omega
       simp [he, he', Function.update_of_ne he']

 def moveHead (h : ℕ) (m : Fin 3) : ℕ := h+m.val-1

 theorem moveHead_encode (R : ℕ) (z : ℤ) (m : Fin 3)
     (hbefore : 0 ≤ z+R) (hafter : 0 ≤ z+(m.val : ℤ)-1+R) :
     moveHead (z+R).toNat m = (z+(m.val : ℤ)-1+R).toNat := by
   unfold moveHead
   omega

 def stepBody (M : OTM) (answer : Bool) (c : Body M) : Body M :=
   if c.1 = 1 ∨ c.1 = 2 then c
   else if c.1 = 3 then (if answer then 4 else 5, c.2)
   else
     let d := M.δ c.1 (c.2.1.getD c.2.2.1 0) (c.2.2.2.1.getD c.2.2.2.2 0)
     (d.1, c.2.1.set c.2.2.1 d.2.1, moveHead c.2.2.1 d.2.2.1,
       c.2.2.2.1.set c.2.2.2.2 d.2.2.2.1, moveHead c.2.2.2.2 d.2.2.2.2)

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM

 theorem set_eq_parts {α : Type} (l : List α) (j : ℕ) (a : α) :
     l.set j a = if j < l.length then l.take j ++ a::l.drop (j+1) else l := by
   induction l generalizing j with
   | nil => cases j <;> rfl
   | cons b l ih =>
     cases j with
     | zero => rfl
     | succ j =>
       simp only [List.set_cons_succ, List.length_cons, Nat.succ_lt_succ_iff, List.take_succ_cons,
         List.drop_succ_cons]
       rw [ih]
       split <;> simp_all

 theorem set_poly {α : Type} (enc : α ↪ List Bool) :
     ComputableTidilyInPolyTime (fun p : (List α × ℕ) × α => p.1.1.set p.1.2 p.2)
       (encPair (encPair (encList enc) encUnary) enc) (encList enc) := by
   simp_rw [set_eq_parts]
   apply ComputableTidilyInPolyTime.ite_decide
   · fun_prop
   · apply ComputableTidilyInPolyTime.listAppend'
     · fun_prop
     · apply ComputableTidilyInPolyTime.cons'
       · fun_prop
       · apply ComputableTidilyInPolyTime.listDropWithInput
         · fun_prop
         · fun_prop
   · fun_prop

 def readSymbols {g : ℕ} (tape : List (Fin (g+3))) : List Bool :=
   ((tape.map OTM.bitOf).takeWhile (·.isSome)).reduceOption

 theorem readSymbols_cons {g : ℕ} (a : Fin (g+3)) (l : List (Fin (g+3))) :
     readSymbols (a::l) = match OTM.bitOf a with
       | none => []
       | some b => b::readSymbols l := by
   cases h : OTM.bitOf a <;> simp [readSymbols, h]

 theorem readSymbols_prefix {g : ℕ} (l : List (Fin (g+3))) :
     readSymbols l =
       (l.take ((l.map fun a => (OTM.bitOf a).isSome).idxOf false)).map (fun a => (OTM.bitOf a).getD false) := by
   induction l with
   | nil => rfl
   | cons a l ih =>
     rw [readSymbols_cons]
     cases h : OTM.bitOf a with
     | none => simp [h]
     | some b => simp [h, ih]

 theorem readSymbols_poly (g : ℕ) :
     ComputableTidilyInPolyTime (readSymbols (g := g)) (encList (FiniteCodec.encFin (g+3))) encBits := by
   let enc := FiniteCodec.encFin (g+3)
   have hflags : ComputableTidilyInPolyTime (fun l : List (Fin (g+3)) => l.map fun a => (OTM.bitOf a).isSome)
       (encList enc) (encList encBool) := ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.of_finite _)
   have hindex : ComputableTidilyInPolyTime
       (fun l : List (Fin (g+3)) => (l.map fun a => (OTM.bitOf a).isSome).idxOf false)
       (encList enc) encUnary := by
     apply (ComputableTidilyInPolyTime.idxOfWithInput (encA := encBool))
     · exact hflags
     · fun_prop
   have hprefix : ComputableTidilyInPolyTime
       (fun l : List (Fin (g+3)) => l.take ((l.map fun a => (OTM.bitOf a).isSome).idxOf false))
       (encList enc) (encList enc) := by
     exact ComputableTidilyInPolyTime.listTakeWithInput ComputableTidilyInPolyTime.id' hindex
   have hbits := (ComputableTidilyInPolyTime.map
     (encA := enc) (encB := encBool) (ComputableTidilyInPolyTime.of_finite
       (fun a : Fin (g+3) => (OTM.bitOf a).getD false))).comp hprefix
   have hraw := (bits_encList_polyTime encBool).2.tidy.comp hbits
   convert hraw using 1
   funext l
   exact readSymbols_prefix l

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM

 abbrev DeltaResult (M : OTM) := Fin (M.k+6) × Fin (M.g+3) × Fin 3 × Fin (M.g+3) × Fin 3
 def deltaEnc (M : OTM) : DeltaResult M ↪ List Bool :=
   encPair (FiniteCodec.encFin (M.k+6)) (encPair (FiniteCodec.encFin (M.g+3))
     (encPair (FiniteCodec.encFin 3) (encPair (FiniteCodec.encFin (M.g+3)) (FiniteCodec.encFin 3))))

 def deltaBody (M : OTM) (c : Body M) : DeltaResult M :=
   M.δ c.1 (c.2.1.getD c.2.2.1 0) (c.2.2.2.1.getD c.2.2.2.2 0)

 theorem deltaBody_poly (M : OTM) : ComputableTidilyInPolyTime (deltaBody M) (bodyEnc M) (deltaEnc M) := by
   have htable : ComputableTidilyInPolyTime
       (fun p : Fin (M.k+6) × Fin (M.g+3) × Fin (M.g+3) => M.δ p.1 p.2.1 p.2.2)
       (encPair (FiniteCodec.encFin (M.k+6)) (encPair (FiniteCodec.encFin (M.g+3)) (FiniteCodec.encFin (M.g+3))))
       (deltaEnc M) := ComputableTidilyInPolyTime.of_finite _
   apply htable.comp (g := fun c : Body M => (c.1, c.2.1.getD c.2.2.1 0, c.2.2.2.1.getD c.2.2.2.2 0))
   unfold bodyEnc
   apply ComputableTidilyInPolyTime.prod
   · fun_prop
   · apply ComputableTidilyInPolyTime.prod
     · fun_prop
     · fun_prop

 theorem moveHead_poly : ComputableTidilyInPolyTime (fun p : ℕ × Fin 3 => moveHead p.1 p.2)
     (encPair encUnary (FiniteCodec.encFin 3)) encUnary := by
   have hm : ComputableTidilyInPolyTime (fun m : Fin 3 => m.val) (FiniteCodec.encFin 3) encUnary :=
     ComputableTidilyInPolyTime.of_finite _
   unfold moveHead
   fun_prop

 def normalBody (M : OTM) (c : Body M) : Body M :=
   let d := deltaBody M c
   (d.1, c.2.1.set c.2.2.1 d.2.1, moveHead c.2.2.1 d.2.2.1,
     c.2.2.2.1.set c.2.2.2.2 d.2.2.2.1, moveHead c.2.2.2.2 d.2.2.2.2)

 theorem normalBody_poly (M : OTM) : ComputableTidilyInPolyTime (normalBody M) (bodyEnc M) (bodyEnc M) := by
   have hd := deltaBody_poly M
   have hwset := set_poly (FiniteCodec.encFin (M.g+3))
   unfold normalBody
   change ComputableTidilyInPolyTime
     (fun c : Body M => ((deltaBody M c).1, c.2.1.set c.2.2.1 (deltaBody M c).2.1,
       moveHead c.2.2.1 (deltaBody M c).2.2.1,
       c.2.2.2.1.set c.2.2.2.2 (deltaBody M c).2.2.2.1,
       moveHead c.2.2.2.2 (deltaBody M c).2.2.2.2)) (bodyEnc M) (bodyEnc M)
   unfold bodyEnc
   apply ComputableTidilyInPolyTime.prod
   · exact (ComputableTidilyInPolyTime.fst _ _).comp hd
   · apply ComputableTidilyInPolyTime.prod
     · apply hwset.comp (g := fun c : Body M => ((c.2.1,c.2.2.1),(deltaBody M c).2.1))
       fun_prop (disch := unfold bodyEnc deltaEnc at *; fun_prop)
     · apply ComputableTidilyInPolyTime.prod
       · apply moveHead_poly.comp (g := fun c : Body M => (c.2.2.1,(deltaBody M c).2.2.1))
         fun_prop (disch := unfold bodyEnc deltaEnc at *; fun_prop)
       · apply ComputableTidilyInPolyTime.prod
         · apply hwset.comp (g := fun c : Body M => ((c.2.2.2.1,c.2.2.2.2),(deltaBody M c).2.2.2.1))
           fun_prop (disch := unfold bodyEnc deltaEnc at *; fun_prop)
         · apply moveHead_poly.comp (g := fun c : Body M => (c.2.2.2.2,(deltaBody M c).2.2.2.2))
           fun_prop (disch := unfold bodyEnc deltaEnc at *; fun_prop)

 theorem stepBody_poly (M : OTM) :
     ComputableTidilyInPolyTime (fun p : Bool × Body M => stepBody M p.1 p.2)
       (encPair encBool (bodyEnc M)) (bodyEnc M) := by
   change ComputableTidilyInPolyTime
     (fun p : Bool × Body M => if p.2.1 = 1 ∨ p.2.1 = 2 then p.2
       else if p.2.1 = 3 then (if p.1 then 4 else 5, p.2.2) else normalBody M p.2)
     (encPair encBool (bodyEnc M)) (bodyEnc M)
   apply ComputableTidilyInPolyTime.ite_decide
   · unfold bodyEnc
     apply ComputableTidilyInPolyTime.decide_or <;> fun_prop
   · exact ComputableTidilyInPolyTime.snd _ _
   · apply ComputableTidilyInPolyTime.ite_decide
     · unfold bodyEnc; fun_prop
     · unfold bodyEnc
       apply ComputableTidilyInPolyTime.prod
       · have h : ComputableTidilyInPolyTime (fun b : Bool => (if b then 4 else 5 : Fin (M.k+6))) encBool (FiniteCodec.encFin (M.k+6)) :=
           ComputableTidilyInPolyTime.of_finite _
         exact h.comp (ComputableTidilyInPolyTime.fst _ _)
       · fun_prop
     · exact (normalBody_poly M).comp (ComputableTidilyInPolyTime.snd _ _)

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle

 theorem stepBody_encode (M : OTM) (O : Oracle) (R : ℕ) (c : M.Cfg)
     (hw : -(R : ℤ) ≤ c.wh ∧ c.wh ≤ R) (hq : -(R : ℤ) ≤ c.qh ∧ c.qh ≤ R)
     (hnextw : -(R : ℤ) ≤ (M.step O c).wh ∧ (M.step O c).wh ≤ R)
     (hnextq : -(R : ℤ) ≤ (M.step O c).qh ∧ (M.step O c).qh ≤ R) :
     stepBody M (O (OTM.readBits c.query c.qhi)) (encodeBody M R c) = encodeBody M R (M.step O c) := by
   by_cases hh : c.state = 1 ∨ c.state = 2
   · simp [stepBody, encodeBody, OTM.step, hh]
   by_cases h3 : c.state = 3
   · simp (disch := omega) [stepBody, encodeBody, OTM.step, hh, h3, Fin.ext_iff, Nat.mod_eq_of_lt]
   let d := M.δ c.state (c.work c.wh) (c.query c.qh)
   have hs := OTM.Precheck.normal_step M O c hh h3 d.1 d.2.1 d.2.2.2.1 d.2.2.1 d.2.2.2.2 rfl
   have hwa : 0 ≤ c.wh+(d.2.2.1.val : ℤ)-1+R := by rw [hs] at hnextw; dsimp only at hnextw; omega
   have hqa : 0 ≤ c.qh+(d.2.2.2.2.val : ℤ)-1+R := by rw [hs] at hnextq; dsimp only at hnextq; omega
   have hmW := moveHead_encode R c.wh d.2.2.1 (by omega) hwa
   have hmQ := moveHead_encode R c.qh d.2.2.2.2 (by omega) hqa
   have hwup := encodeTape_update M R c.work c.wh hw d.2.1
   have hqup := encodeTape_update M R c.query c.qh hq d.2.2.2.1
   rw [hs]
   simp only [stepBody, encodeBody, hh, h3, ↓reduceIte, encodeTape_at M R c.work c.wh hw,
     encodeTape_at M R c.query c.qh hq]
   change (d.1, (encodeTape M R c.work).set (c.wh+R).toNat d.2.1,
       moveHead (c.wh+R).toNat d.2.2.1,
       (encodeTape M R c.query).set (c.qh+R).toNat d.2.2.2.1,
       moveHead (c.qh+R).toNat d.2.2.2.2) =
     (d.1, encodeTape M R (Function.update c.work c.wh d.2.1),
       (c.wh+(d.2.2.1.val : ℤ)-1+R).toNat,
       encodeTape M R (Function.update c.query c.qh d.2.2.2.1),
       (c.qh+(d.2.2.2.2.val : ℤ)-1+R).toNat)
   rw [hwup, hqup, hmW, hmQ]

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle

 theorem move_bounds (z : ℤ) (m : Fin 3) : z-1 ≤ z+(m.val : ℤ)-1 ∧ z+(m.val : ℤ)-1 ≤ z+1 := by
   have hm := m.isLt
   omega

 theorem cfg_bounds_step (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) (c : M.Cfg)
     (h : -(t : ℤ) ≤ c.wh ∧ c.wh ≤ t ∧ -(t : ℤ) ≤ c.qh ∧ c.qh ≤ t ∧
       c.whi ≤ x.length+t ∧ c.qhi ≤ t) :
     -((t+1 : ℕ) : ℤ) ≤ (M.step O c).wh ∧ (M.step O c).wh ≤ t+1 ∧
       -((t+1 : ℕ) : ℤ) ≤ (M.step O c).qh ∧ (M.step O c).qh ≤ t+1 ∧
       (M.step O c).whi ≤ x.length+(t+1) ∧ (M.step O c).qhi ≤ t+1 := by
   unfold OTM.step
   split
   · try dsimp only
     omega
   · split
     · try dsimp only
       omega
     · try dsimp only
       have hw := move_bounds c.wh (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.1
       have hq := move_bounds c.qh (M.δ c.state (c.work c.wh) (c.query c.qh)).2.2.2.2
       omega

 theorem cfg_bounds (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) :
     let c := M.runCfg O x t;
     -(t : ℤ) ≤ c.wh ∧ c.wh ≤ t ∧ -(t : ℤ) ≤ c.qh ∧ c.qh ≤ t ∧
       c.whi ≤ x.length+t ∧ c.qhi ≤ t := by
   induction t with
   | zero => simp [OTM.runCfg, OTM.init]
   | succ t ih =>
     rw [OTM.runCfg, Function.iterate_succ_apply']
     exact cfg_bounds_step M O x t (M.runCfg O x t) ih

 theorem radius_bounds (M : OTM) (O : Oracle) (x : List Bool) (T t : ℕ) (ht : t ≤ T) :
     let R := x.length+T+1;
     let c := M.runCfg O x t;
     -(R : ℤ) ≤ c.wh ∧ c.wh ≤ R ∧ -(R : ℤ) ≤ c.qh ∧ c.qh ≤ R ∧ c.whi ≤ R ∧ c.qhi ≤ R := by
   have h := cfg_bounds M O x t
   dsimp only at *
   omega

 theorem encodeTape_tail (M : OTM) (R : ℕ) (tape : ℤ → Fin (M.g+3)) :
     (encodeTape M R tape).drop R = (List.range (R+1)).map (fun (j : ℕ) => tape (j : ℤ)) := by
   apply List.ext_getElem
   · simp <;> omega
   · intro j hj hj'
     have hj0 : j < R+1 := by simpa using hj'
     simp only [List.getElem_drop, encodeTape, List.getElem_map, List.getElem_range]
     congr 1
     omega

 theorem readSymbols_range (M : OTM) (R : ℕ) (tape : ℤ → Fin (M.g+3)) :
     NativeCPU.readSymbols ((List.range (R+1)).map (fun (j : ℕ) => tape (j : ℤ))) = OTM.readBits tape R := by
   unfold NativeCPU.readSymbols OTM.readBits
   have hcast : ((R : ℤ)+1).toNat = R+1 := by omega
   rw [hcast]
   rw [List.map_map]
   change (((List.range (R+1)).map (fun (j : ℕ) => OTM.bitOf (tape (j : ℤ)))).takeWhile (·.isSome)).reduceOption =
     (((List.flatMap (fun (j : ℕ) => [(j : ℤ)]) (List.range (R+1))).map (fun j => OTM.bitOf (tape j))).takeWhile (·.isSome)).reduceOption
   rw [← List.map_eq_flatMap, List.map_map]
   rfl

 theorem read_encoded_query (M : OTM) (O : Oracle) (x : List Bool) (T t : ℕ) (ht : t ≤ T) :
     readSymbols ((encodeBody M (x.length+T+1) (M.runCfg O x t)).2.2.2.1.drop (x.length+T+1)) =
       OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi := by
   change readSymbols ((encodeTape M (x.length+T+1) (M.runCfg O x t).query).drop _) = _
   rw [encodeTape_tail, readSymbols_range]
   have hv := (OTM.valid_runCfg M O x t).query
   have hb := (radius_bounds M O x T t ht).2.2.2.2.2
   exact OTM.readBits_of_le _ _ _ hv.zero_hi hb (hv.outside _ (by omega))

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM

 def initialTape (M : OTM) (R : ℕ) (x : List Bool) : List (Fin (M.g+3)) :=
   (List.range (2*R+1)).map fun (j : ℕ) =>
     if R ≤ j ∧ j < R+x.length then OTM.symOf M.g (x.getD (j-R) false) else 0

 theorem initialTape_encode (M : OTM) (R : ℕ) (x : List Bool) :
     initialTape M R x = encodeTape M R (M.init x).work := by
   apply List.map_congr_left
   intro j hj
   have he : (R ≤ j ∧ j < R+x.length) ↔ (0 ≤ (j : ℤ)-R ∧ (j : ℤ)-R < x.length) := by omega
   simp only [OTM.init, ← he]
   split
   · congr 2
     omega
   · rfl

 theorem query_init_encode (M : OTM) (R : ℕ) (x : List Bool) :
     encodeTape M R (M.init x).query = List.replicate (2*R+1) 0 := by simp [encodeTape, OTM.init]

 theorem initialTape_poly (M : OTM) :
     ComputableTidilyInPolyTime (fun p : ℕ × List Bool => initialTape M p.1 p.2)
       (encPair encUnary encBits) (encList (FiniteCodec.encFin (M.g+3))) := by
   have hsym : ComputableTidilyInPolyTime (OTM.symOf M.g) encBool (FiniteCodec.encFin (M.g+3)) :=
     ComputableTidilyInPolyTime.of_finite _
   unfold initialTape
   apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
   · apply ComputableTidilyInPolyTime.range.comp
     fun_prop
   · apply ComputableTidilyInPolyTime.ite_decide
     · apply ComputableTidilyInPolyTime.decide_and <;> fun_prop
     · apply hsym.comp
       fun_prop
     · fun_prop

 def radius (p : Polynomial ℕ) (x : List Bool) : ℕ := x.length+p.eval x.length+1
 def initialBody (M : OTM) (R : ℕ) (x : List Bool) : Body M :=
   (0, initialTape M R x, R, List.replicate (2*R+1) 0, R)
 def initialState (M : OTM) (p : Polynomial ℕ) (x : List Bool) : State M :=
   (p.eval x.length, radius p x, initialBody M (radius p x) x)

 theorem initialBody_encode (M : OTM) (R : ℕ) (x : List Bool) :
     initialBody M R x = encodeBody M R (M.init x) := by
   simp only [initialBody, encodeBody, OTM.init, Int.zero_add, Int.toNat_natCast]
   rw [initialTape_encode M R x]
   change (0, encodeTape M R (M.init x).work, R, List.replicate (2*R+1) 0, R) =
     (0, encodeTape M R (M.init x).work, R, encodeTape M R (M.init x).query, R)
   rw [query_init_encode M R x]

 theorem radius_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (radius p) encBits encUnary := by
   unfold radius
   have hp := ComputableTidilyInPolyTime.unary_eval p
   fun_prop

 theorem initialState_poly (M : OTM) (p : Polynomial ℕ) :
     ComputableTidilyInPolyTime (initialState M p) encBits (stateEnc M) := by
   have hr := radius_poly p
   have hp := (ComputableTidilyInPolyTime.unary_eval p).comp ComputableTidilyInPolyTime.length_bits
   have hi := (initialTape_poly M).comp (hr.prod ComputableTidilyInPolyTime.id')
   unfold initialState initialBody stateEnc bodyEnc
   apply ComputableTidilyInPolyTime.prod hp
   apply ComputableTidilyInPolyTime.prod hr
   apply ComputableTidilyInPolyTime.prod
   · fun_prop
   · apply ComputableTidilyInPolyTime.prod hi
     apply ComputableTidilyInPolyTime.prod hr
     apply ComputableTidilyInPolyTime.prod
     · apply ComputableTidilyInPolyTime.replicate
       · fun_prop
       · fun_prop
     · exact hr

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl

 def queryBody (M : OTM) (R : ℕ) (c : Body M) : Word := readSymbols (c.2.2.2.1.drop R)
 def outputBody (M : OTM) (decision : Bool) (R : ℕ) (c : Body M) : Word :=
   if decision then [decide (c.1 = 1)] else readSymbols (c.2.1.drop R)

 def response (M : OTM) (decision : Bool) (st : State M) : Word :=
   if st.1 = 0 then OracleDriver.record true false [] (outputBody M decision st.2.1 st.2.2)
   else OracleDriver.record false false (queryBody M st.2.1 st.2.2) (stateEnc M st)

 noncomputable def cpu (M : OTM) (p : Polynomial ℕ) (decision : Bool) (w : Word) : Word :=
   if w.headD false then
     let st := (stateDecoder M).decode ((frames (w.drop 3)).tail.headD [])
     response M decision (st.1-1, st.2.1, stepBody M (w.getD 2 false) st.2.2)
   else if (w.drop 1).headD false then (frames (w.drop 3)).tail.headD []
   else response M decision (initialState M p (w.drop 2))

 theorem frames_two (q s : Word) : frames (frame q ++ frame s) = [q,s] := by
   rw [frames_frame_append]
   have hs := frames_frame_append s []
   simp only [List.append_nil, frames_nil] at hs
   rw [hs]

 theorem cpu_initial (M : OTM) (p : Polynomial ℕ) (decision : Bool) (x : Word) :
     cpu M p decision (OracleDriver.shifted x) = response M decision (initialState M p x) := by
   simp [cpu, OracleDriver.shifted]

 theorem cpu_continue (M : OTM) (p : Polynomial ℕ) (decision answer : Bool) (q : Word) (st : State M) :
     cpu M p decision (OracleDriver.record false answer q (stateEnc M st)) =
       response M decision (st.1-1, st.2.1, stepBody M answer st.2.2) := by
   simp [cpu, OracleDriver.record, frames_two, Decoder.decode_enc]

 theorem cpu_final (M : OTM) (p : Polynomial ℕ) (decision answer : Bool) (q out : Word) :
     cpu M p decision (OracleDriver.finalRecord answer q out) = out := by
   simp [cpu, OracleDriver.finalRecord, frames_two]

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl

 theorem frame_poly : ComputableTidilyInPolyTime frame encBits encBits :=
   ComputableTidilyInPolyTime.of_linear (ComputableTidilyInLinearTimeAndSpace.of_frame (fun _ => rfl))

 theorem record_poly :
     ComputableTidilyInPolyTime (fun p : Bool × Bool × Word × Word => OracleDriver.record p.1 p.2.1 p.2.2.1 p.2.2.2)
       (encPair encBool (encPair encBool (encPair encBits encBits))) encBits := by
   have hf := frame_poly
   unfold OracleDriver.record
   fun_prop

 theorem queryBody_poly (M : OTM) :
     ComputableTidilyInPolyTime (fun p : ℕ × Body M => queryBody M p.1 p.2)
       (encPair encUnary (bodyEnc M)) encBits := by
   apply (readSymbols_poly M.g).comp (g := fun p : ℕ × Body M => p.2.2.2.2.1.drop p.1)
   unfold bodyEnc
   fun_prop

 theorem outputBody_poly (M : OTM) (decision : Bool) :
     ComputableTidilyInPolyTime (fun p : ℕ × Body M => outputBody M decision p.1 p.2)
       (encPair encUnary (bodyEnc M)) encBits := by
   cases decision with
   | false =>
     apply (readSymbols_poly M.g).comp (g := fun p : ℕ × Body M => p.2.2.1.drop p.1)
     unfold bodyEnc
     fun_prop
   | true =>
     unfold outputBody bodyEnc
     simp only [Bool.true_eq, if_true]
     fun_prop

 theorem response_poly (M : OTM) (decision : Bool) :
     ComputableTidilyInPolyTime (response M decision) (stateEnc M) encBits := by
   have hq := (queryBody_poly M).comp
     (ComputableTidilyInPolyTime.snd encUnary (encPair encUnary (bodyEnc M)))
   have ho := (outputBody_poly M decision).comp
     (ComputableTidilyInPolyTime.snd encUnary (encPair encUnary (bodyEnc M)))
   have he := ComputableTidilyInPolyTime.encode (stateEnc M)
   unfold response
   apply ComputableTidilyInPolyTime.ite_decide
   · unfold stateEnc; fun_prop
   · apply record_poly.comp (g := fun st : State M => (true,false,[],outputBody M decision st.2.1 st.2.2))
     exact (ComputableTidilyInPolyTime.const true).prod
       ((ComputableTidilyInPolyTime.const false).prod ((ComputableTidilyInPolyTime.const []).prod ho))
   · apply record_poly.comp (g := fun st : State M => (false,false,queryBody M st.2.1 st.2.2,stateEnc M st))
     exact (ComputableTidilyInPolyTime.const false).prod
       ((ComputableTidilyInPolyTime.const false).prod (hq.prod he))

 def parseStateWord (w : Word) : Word := (frames (w.drop 3)).tail.headD []

 theorem parseStateWord_poly : ComputableTidilyInPolyTime parseStateWord encBits encBits := by
   have hf := computableInDegree_frames.computableInPolyTime.tidy
   unfold parseStateWord
   apply (ComputableTidilyInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
   apply (ComputableTidilyInPolyTime.tail (encA := encBits) (encL := encList encBits)).comp
   apply hf.comp
   fun_prop

 def advanceState (M : OTM) (answer : Bool) (st : State M) : State M :=
   (st.1-1, st.2.1, stepBody M answer st.2.2)

 theorem advanceState_poly (M : OTM) :
     ComputableTidilyInPolyTime (fun p : Bool × State M => advanceState M p.1 p.2)
       (encPair encBool (stateEnc M)) (stateEnc M) := by
   have hs := stepBody_poly M
   unfold advanceState stateEnc
   apply ComputableTidilyInPolyTime.prod
   · fun_prop
   · apply ComputableTidilyInPolyTime.prod
     · fun_prop
     · apply hs.comp (g := fun p : Bool × State M => (p.1,p.2.2.2))
       fun_prop

 theorem cpu_poly (M : OTM) (p : Polynomial ℕ) (decision : Bool) :
     ComputableTidilyInPolyTime (cpu M p decision) encBits encBits := by
   have hd := (stateDecoder M).computableInPolyTime.tidy.comp parseStateWord_poly
   have hr := response_poly M decision
   have hi := initialState_poly M p
   have ha := advanceState_poly M
   unfold cpu
   apply (ComputableTidilyInPolyTime.headD false).cond
   · apply hr.comp (g := fun w : Word => advanceState M (w.getD 2 false)
       ((stateDecoder M).decode (parseStateWord w)))
     apply ha.comp (g := fun w : Word => (w.getD 2 false,(stateDecoder M).decode (parseStateWord w)))
     apply ComputableTidilyInPolyTime.prod
     · fun_prop
     · exact hd
   · apply ComputableTidilyInPolyTime.cond
     · fun_prop
     · exact parseStateWord_poly
     · apply hr.comp (g := fun w : Word => initialState M p (w.drop 2))
       apply hi.comp (g := fun w : Word => w.drop 2)
       fun_prop

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl

 theorem encFin_length (n : ℕ) (a : Fin n) : (FiniteCodec.encFin n a).length = a.val := by
   change (List.replicate a.val true).length = a.val
   simp

 theorem encList_length_le {α : Type} (enc : α ↪ Word) (K : ℕ) (hk : ∀ a, (enc a).length ≤ K) (l : List α) :
     (encList enc l).length ≤ (2*K+1)*l.length := by
   induction l with
   | nil => simp
   | cons a l ih =>
     rw [encList_cons, List.length_append, length_frame]
     have ha := hk a
     simp only [List.length_cons]
     nlinarith

 theorem readSymbols_length {g : ℕ} (l : List (Fin (g+3))) : (readSymbols l).length ≤ l.length := by
   induction l with
   | nil => rfl
   | cons a l ih =>
     rw [readSymbols_cons]
     cases h : OTM.bitOf a <;> simp [ih]

 theorem body_size (M : OTM) (R : ℕ) (c : M.Cfg)
     (hw : -(R : ℤ) ≤ c.wh ∧ c.wh ≤ R) (hq : -(R : ℤ) ≤ c.qh ∧ c.qh ≤ R) :
     (bodyEnc M (encodeBody M R c)).length ≤ 100*(M.k+M.g+10)*(R+1) := by
   have hs (a : Fin (M.g+3)) : (FiniteCodec.encFin (M.g+3) a).length ≤ M.g+2 := by
     rw [encFin_length]
     have ha := a.isLt
     omega
   have hW := encList_length_le (FiniteCodec.encFin (M.g+3)) (M.g+2) hs (encodeTape M R c.work)
   have hQ := encList_length_le (FiniteCodec.encFin (M.g+3)) (M.g+2) hs (encodeTape M R c.query)
   simp only [length_encodeTape] at hW hQ
   have hheadW : (c.wh+R).toNat ≤ 2*R := by omega
   have hheadQ : (c.qh+R).toNat ≤ 2*R := by omega
   have hstate := c.state.isLt
   simp only [bodyEnc, encodeBody, encPair_apply, List.length_append, length_frame,
     encFin_length, encUnary_apply, List.length_replicate]
   nlinarith

 theorem query_size (M : OTM) (R : ℕ) (c : Body M) (h : c.2.2.2.1.length = 2*R+1) :
     (queryBody M R c).length ≤ R+1 := by
   have hh := readSymbols_length (c.2.2.2.1.drop R)
   simp only [List.length_drop, h] at hh
   change (readSymbols (c.2.2.2.1.drop R)).length ≤ R+1
   omega

 theorem output_size (M : OTM) (decision : Bool) (R : ℕ) (c : Body M) (h : c.2.1.length = 2*R+1) :
     (outputBody M decision R c).length ≤ R+1 := by
   cases decision with
   | true => simp [outputBody]
   | false =>
     have hh := readSymbols_length (c.2.1.drop R)
     simp only [List.length_drop, h] at hh
     simp only [outputBody, Bool.false_eq_true, ↓reduceIte]
     omega

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl

 def runtimeState (M : OTM) (O : Oracle) (x : Word) (T t : ℕ) : State M :=
   (T-t, x.length+T+1, encodeBody M (x.length+T+1) (M.runCfg O x t))

 theorem runtime_initial (M : OTM) (O : Oracle) (p : Polynomial ℕ) (x : Word) :
     initialState M p x = runtimeState M O x (p.eval x.length) 0 := by
   simp only [initialState, runtimeState, radius, Nat.sub_zero, OTM.runCfg, Function.iterate_zero_apply]
   rw [initialBody_encode]

 theorem read_encoded_work (M : OTM) (O : Oracle) (x : Word) (T t : ℕ) (ht : t ≤ T) :
     readSymbols ((encodeBody M (x.length+T+1) (M.runCfg O x t)).2.1.drop (x.length+T+1)) =
       OTM.readBits (M.runCfg O x t).work (M.runCfg O x t).whi := by
   change readSymbols ((encodeTape M (x.length+T+1) (M.runCfg O x t).work).drop _) = _
   rw [encodeTape_tail, readSymbols_range]
   have hv := (OTM.valid_runCfg M O x t).work
   have hb := (radius_bounds M O x T t ht).2.2.2.2.1
   exact OTM.readBits_of_le _ _ _ hv.zero_hi hb (hv.outside _ (by omega))

 def nativeOutput (M : OTM) (O : Oracle) (x : Word) (T : ℕ) (decision : Bool) : Word :=
   if decision then [(M.result O x T).getD false] else M.output O x T

 theorem runtime_output (M : OTM) (O : Oracle) (x : Word) (T : ℕ) (decision : Bool) :
     outputBody M decision (x.length+T+1) (encodeBody M (x.length+T+1) (M.runCfg O x T)) =
       nativeOutput M O x T decision := by
   cases decision with
   | false => exact read_encoded_work M O x T T le_rfl
   | true =>
     unfold outputBody nativeOutput
     simp only [Bool.true_eq, ↓reduceIte]
     have he : (M.result O x T).getD false = decide ((M.runCfg O x T).state = 1) := by
       by_cases h1 : (M.runCfg O x T).state = 1
       · simp [OTM.result, h1]
       · by_cases h2 : (M.runCfg O x T).state = 2 <;> simp (disch := omega) [OTM.result, h1, h2, Fin.ext_iff, Nat.mod_eq_of_lt]
     rw [he]
     rfl

 theorem runtime_advance (M : OTM) (O : Oracle) (x : Word) (T t : ℕ) (ht : t < T) :
     advanceState M (O (queryBody M (x.length+T+1) (runtimeState M O x T t).2.2)) (runtimeState M O x T t) =
       runtimeState M O x T (t+1) := by
   have h := radius_bounds M O x T t (by omega)
   have hn := radius_bounds M O x T (t+1) (by omega)
   have hs : M.runCfg O x (t+1) = M.step O (M.runCfg O x t) := Function.iterate_succ_apply' _ _ _
   rw [hs] at hn
   have hstep := stepBody_encode M O (x.length+T+1) (M.runCfg O x t)
     ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2.1⟩ ⟨hn.1,hn.2.1⟩ ⟨hn.2.2.1,hn.2.2.2.1⟩
   have hq := read_encoded_query M O x T t (by omega)
   change queryBody M (x.length+T+1) (encodeBody M (x.length+T+1) (M.runCfg O x t)) = _ at hq
   unfold advanceState runtimeState
   rw [hq, hstep, ← hs]
   congr 1 <;> omega

 def traceBound (M : OTM) (x : Word) (T : ℕ) : ℕ := 1000*(M.k+M.g+10)*(x.length+T+2)

 theorem runtime_state_size (M : OTM) (O : Oracle) (x : Word) (T t : ℕ) (ht : t ≤ T) :
     (stateEnc M (runtimeState M O x T t)).length ≤ 200*(M.k+M.g+10)*(x.length+T+2) := by
   have h := radius_bounds M O x T t ht
   have hs := body_size M (x.length+T+1) (M.runCfg O x t) ⟨h.1,h.2.1⟩ ⟨h.2.2.1,h.2.2.2.1⟩
   simp only [runtimeState, stateEnc, encPair_apply, List.length_append, length_frame,
     encUnary_apply, List.length_replicate]
   have ht' : T-t ≤ x.length+T+1 := by omega
   nlinarith

 theorem runtime_query_size (M : OTM) (O : Oracle) (x : Word) (T t : ℕ) :
     (queryBody M (x.length+T+1) (runtimeState M O x T t).2.2).length ≤ x.length+T+2 := by
   apply query_size M
   simp [runtimeState, encodeBody]

 theorem runtime_record_size (M : OTM) (O : Oracle) (x : Word) (T t : ℕ) (ht : t ≤ T)
     (done answer : Bool) :
     (OracleDriver.record done answer
       (queryBody M (x.length+T+1) (runtimeState M O x T t).2.2)
       (stateEnc M (runtimeState M O x T t))).length ≤ traceBound M x T := by
   have hs := runtime_state_size M O x T t ht
   have hq := runtime_query_size M O x T t
   simp only [OracleDriver.record, List.length_cons, List.length_append, length_frame]
   unfold traceBound
   nlinarith

 theorem runtime_done_size (M : OTM) (O : Oracle) (x : Word) (T : ℕ) (decision : Bool) :
     (OracleDriver.record true false [] (nativeOutput M O x T decision)).length ≤ traceBound M x T := by
   have ho := output_size M decision (x.length+T+1) (encodeBody M (x.length+T+1) (M.runCfg O x T))
     (by simp [encodeBody])
   rw [runtime_output] at ho
   simp only [OracleDriver.record, List.length_cons, List.length_append, length_frame, List.length_nil, Nat.mul_zero, Nat.zero_add]
   unfold traceBound
   nlinarith

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeCPU
open QAdvFew.PoQOracle Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl

 theorem cpu_native_trace (M : OTM) (p : Polynomial ℕ) (decision : Bool) (O : Oracle) (x : Word) :
     OracleDriver.Trace (cpu M p decision) O (traceBound M x (p.eval x.length))
       (OracleDriver.shifted x) (nativeOutput M O x (p.eval x.length) decision) (p.eval x.length) := by
   let T := p.eval x.length
   let B := traceBound M x T
   have go : ∀ m t : ℕ, m+t=T → ∀ input : Word,
       input.length ≤ B → cpu M p decision input = response M decision (runtimeState M O x T t) →
       OracleDriver.Trace (cpu M p decision) O B input (nativeOutput M O x T decision) m := by
     intro m
     induction m with
     | zero =>
       intro t h input hinput hcpu
       have ht : t=T := by omega
       subst t
       have hz : (runtimeState M O x T T).1 = 0 := by simp [runtimeState]
       have hr : cpu M p decision input = OracleDriver.record true false [] (nativeOutput M O x T decision) := by
         rw [hcpu, response, if_pos hz]
         exact congrArg (OracleDriver.record true false []) (runtime_output M O x T decision)
       exact OracleDriver.Trace.done input false [] (nativeOutput M O x T decision)
         (nativeOutput M O x T decision) hinput (runtime_done_size M O x T decision) hr
         (cpu_final M p decision false [] (nativeOutput M O x T decision))
     | succ m ih =>
       intro t h input hinput hcpu
       have ht : t<T := by omega
       let st := runtimeState M O x T t
       let q := queryBody M (x.length+T+1) st.2.2
       let s := stateEnc M st
       have hn : st.1 ≠ 0 := by dsimp [st, runtimeState]; omega
       have hr : cpu M p decision input = OracleDriver.record false false q s := by
         rw [hcpu, response, if_neg hn]
         rfl
       have hnext : cpu M p decision (OracleDriver.record false (O q) q s) =
           response M decision (runtimeState M O x T (t+1)) := by
         rw [cpu_continue]
         change response M decision (advanceState M (O q) st) = _
         rw [runtime_advance M O x T t ht]
       have hsize : (OracleDriver.record false (O q) q s).length ≤ B :=
         runtime_record_size M O x T t (by omega) false (O q)
       have htail := ih (t+1) (by omega) (OracleDriver.record false (O q) q s) hsize hnext
       exact OracleDriver.Trace.query input false q s (nativeOutput M O x T decision) m hinput
         (runtime_record_size M O x T t (by omega) false false) hr htail
   apply go T 0 (by omega)
   · simp only [OracleDriver.shifted, List.length_cons]
     dsimp [B, traceBound]
     nlinarith
   · rw [cpu_initial, runtime_initial M O p x]

 theorem native_protocol (M : OTM) (p : Polynomial ℕ) (decision : Bool) :
     ∃ C : Word → Word, ComputableInPolyTime C encBits encBits ∧
       ∃ B : Polynomial ℕ, ∀ O : Oracle, ∀ x : Word,
         OracleDriver.Trace C O (B.eval x.length) (OracleDriver.shifted x)
           (nativeOutput M O x (p.eval x.length) decision) (p.eval x.length) := by
   refine ⟨cpu M p decision, ComputableInPolyTime.of_tidy (cpu_poly M p decision),
     1000*Polynomial.C (M.k+M.g+10)*(Polynomial.X+p+2), ?_⟩
   intro O x
   simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_add,
     Polynomial.eval_X, traceBound] using cpu_native_trace M p decision O x

end StudentTeacher976.Adaptivity.NativeCPU
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TupleCodec
open Turing.MultiTapeTM QAdvFew.PoQOracle

 def converter : Transducer Bool (Option Bool) where
   q₀ := none
   step
     | none, b => (some b, [])
     | some true, b => (none, [true,b])
     | some false, _ => (none, [false])
   final _ := []
   length_step_le q b := by cases q with
     | none => simp
     | some a => cases a <;> simp
   length_final_le _ := by simp

 theorem convert_nil : converter.run none [] = [] := rfl
 theorem convert_pair (a b : Bool) (w : List Bool) :
     converter.run none (a::b::w) = (if a then [true,b] else [false]) ++ converter.run none w := by
   cases a <;> rfl

 theorem convert_encoded (w v : List Bool) :
     converter.run none (w.flatMap (fun b => [true,b]) ++ [false,false] ++ v) =
       frame w ++ converter.run none v := by
   induction w with
   | nil => rfl
   | cons b w ih =>
     change true::b::converter.run none (w.flatMap (fun b => [true,b]) ++ [false,false] ++ v) =
       true::b::(frame w ++ converter.run none v)
     rw [ih]

 theorem convert_tup (ws : List (List Bool)) : converter.run none (tup ws) = encList encBits ws := by
   induction ws with
   | nil => rfl
   | cons w ws ih =>
     simp only [tup, List.flatMap_cons] at *
     rw [convert_encoded, ih, encList_cons]
     rfl

 def decodeTuple (w : List Bool) : List (List Bool) := frames (converter.run none w)

 theorem decode_tup (ws : List (List Bool)) : decodeTuple (tup ws) = ws := by
   rw [decodeTuple, convert_tup, frames_encList]
   exact List.map_id ws

 theorem converter_poly : ComputableInPolyTime (converter.run none) encBits encBits := by
   have htm (w : List Bool) := converter.computesInTimeAndSpace_toTM w
   apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2*n+3) (by fun_prop)
   refine ⟨0, _, inferInstance, converter.toTM, fun w => ?_⟩
   exact htm w

 theorem decoder_poly : ComputableInPolyTime decodeTuple encBits (encList encBits) := by
   exact computableInDegree_frames.computableInPolyTime.comp converter_poly

 def encoder : Transducer Bool Bool where
   q₀ := false
   step
     | false, true => (true, [true])
     | false, false => (false, [false,false])
     | true, b => (false, [b])
   final _ := []
   length_step_le q b := by cases q <;> cases b <;> simp
   length_final_le _ := by simp

 theorem encoder_frame (w v : List Bool) : encoder.run false (frame w ++ v) =
     (w.flatMap (fun b => [true,b]) ++ [false,false]) ++ encoder.run false v := by
   induction w with
   | nil => rfl
   | cons b w ih =>
     change true::b::encoder.run false (frame w ++ v) =
       true::b::((w.flatMap (fun b => [true,b]) ++ [false,false]) ++ encoder.run false v)
     rw [ih]

 theorem encoder_list (ws : List (List Bool)) : encoder.run false (encList encBits ws) = tup ws := by
   induction ws with
   | nil => rfl
   | cons w ws ih =>
     rw [encList_cons]
     change encoder.run false (frame w ++ encList encBits ws) = _
     rw [encoder_frame, ih]
     rfl

 theorem encoder_raw_poly : ComputableInPolyTime (encoder.run false) encBits encBits := by
   apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2*n+3) (by fun_prop)
   exact ⟨0, _, inferInstance, encoder.toTM, fun w => encoder.computesInTimeAndSpace_toTM w⟩

 theorem encode_poly : ComputableTidilyInPolyTime tup (encList encBits) encBits := by
   have hh := encoder_raw_poly.tidy.comp (ComputableTidilyInPolyTime.encode (encList encBits))
   exact hh.of_enc_eq fun ws => (encoder_list ws).symm

end StudentTeacher976.Adaptivity.TupleCodec
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 def field (s : Word) (j : ℕ) : Word := (TupleCodec.decodeTuple s).getD j []
 theorem field_poly (j : ℕ) : ComputableTidilyInPolyTime (fun s => field s j) encBits encBits :=
   (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
     (TupleCodec.decoder_poly.tidy.prod (ComputableTidilyInPolyTime.const j))

end StudentTeacher976.Adaptivity.AdviceTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
noncomputable section

def cap (M : OTM) (p : Polynomial ℕ) (x : Word) : ℕ :=
  200*(M.k+M.g+10)*(x.length+p.eval x.length+2)
def encode (x a : Word) (t : ℕ) (u : Word) : Word :=
  tup [x,a,List.replicate t true,u]
def initial (M : OTM) (p : Polynomial ℕ) (x a : Word) : Word :=
  encode x a 0 (NativeCPU.stateEnc M (NativeCPU.initialState M p x))
def step (M : OTM) (p : Polynomial ℕ) (s : Word) : Word :=
  let x := field s 0
  let a := field s 1
  let t := (field s 2).length
  let st := (NativeCPU.stateDecoder M).decode (field s 3)
  encode x a (t+1) ((NativeCPU.stateEnc M (NativeCPU.advanceState M (a.getD t false) st)).take (cap M p x))
def simulate (M : OTM) (p : Polynomial ℕ) (x a : Word) (t : ℕ) : Word :=
  (step M p)^[t] (initial M p x a)
def stateAt (M : OTM) (p : Polynomial ℕ) (x a : Word) (t : ℕ) : NativeCPU.State M :=
  (NativeCPU.stateDecoder M).decode (field (simulate M p x a t) 3)
def queryAt (M : OTM) (p : Polynomial ℕ) (x a : Word) (t : ℕ) : Word :=
  NativeCPU.queryBody M (stateAt M p x a t).2.1 (stateAt M p x a t).2.2

def runtimeCode (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x a : Word) (t : ℕ) : Word :=
  encode x a t (NativeCPU.stateEnc M (NativeCPU.runtimeState M O x (p.eval x.length) t))
def Agreement (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x a : Word) (t : ℕ) : Prop :=
  simulate M p x a t=runtimeCode M p O x a t

def Consistent (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x a : Word) : Prop :=
  ∀ t<p.eval x.length,a.getD t false=O (queryAt M p x a t)

theorem agreement_zero (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x a : Word) :
    Agreement M p O x a 0 := by
  simp only [Agreement,simulate,Function.iterate_zero_apply,initial,runtimeCode]
  rw [NativeCPU.runtime_initial M O p x]

theorem stateAt_of_agreement (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x a : Word) (t : ℕ)
    (h : Agreement M p O x a t) :
    stateAt M p x a t=NativeCPU.runtimeState M O x (p.eval x.length) t := by
  change simulate M p x a t=runtimeCode M p O x a t at h
  unfold stateAt
  rw [h]
  simp [runtimeCode,encode,field,TupleCodec.decode_tup,Decoder.decode_enc]

theorem agreement_succ (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x a : Word) (t : ℕ)
    (ht : t<p.eval x.length) (h : Agreement M p O x a t)
    (ha : a.getD t false=O (NativeCPU.queryBody M (x.length+p.eval x.length+1)
      (NativeCPU.runtimeState M O x (p.eval x.length) t).2.2)) :
    Agreement M p O x a (t+1) := by
  have hs := NativeCPU.runtime_state_size M O x (p.eval x.length) (t+1) (by omega)
  change (NativeCPU.stateEnc M (NativeCPU.runtimeState M O x (p.eval x.length) (t+1))).length≤cap M p x at hs
  change (step M p)^[t+1] (initial M p x a)=_
  rw [Function.iterate_succ_apply']
  change step M p (simulate M p x a t)=_
  change simulate M p x a t=runtimeCode M p O x a t at h
  rw [h]
  simp only [step,runtimeCode,encode,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
    List.length_replicate,Decoder.decode_enc]
  rw [ha,NativeCPU.runtime_advance M O x (p.eval x.length) t ht,List.take_of_length_le hs]

theorem agreement_of_consistent (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x a : Word)
    (hc : Consistent M p O x a) (t : ℕ) (ht : t≤p.eval x.length) :
    Agreement M p O x a t := by
  induction t with
  | zero => exact agreement_zero M p O x a
  | succ t ih =>
    have htt : t<p.eval x.length := by omega
    have hh := ih (by omega)
    apply agreement_succ M p O x a t htt hh
    have ha := hc t htt
    rw [queryAt,stateAt_of_agreement M p O x a t hh] at ha
    exact ha

def actualAnswers (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x : Word) : Word :=
  List.ofFn (fun t : Fin (p.eval x.length) => O (NativeCPU.queryBody M (x.length+p.eval x.length+1)
    (NativeCPU.runtimeState M O x (p.eval x.length) t.val).2.2))

theorem actualAnswers_length (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x : Word) :
    (actualAnswers M p O x).length=p.eval x.length := by simp [actualAnswers]

theorem actualAnswers_getD (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x : Word) (t : ℕ)
    (ht : t<p.eval x.length) :
    (actualAnswers M p O x).getD t false=O (NativeCPU.queryBody M (x.length+p.eval x.length+1)
      (NativeCPU.runtimeState M O x (p.eval x.length) t).2.2) := by
  rw [List.getD_eq_getElem _ _ (by simpa [actualAnswers] using ht)]
  simp [actualAnswers]

theorem actualAnswers_agreement (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x : Word)
    (t : ℕ) (ht : t≤p.eval x.length) :
    Agreement M p O x (actualAnswers M p O x) t := by
  induction t with
  | zero => exact agreement_zero M p O x _
  | succ t ih =>
    apply agreement_succ M p O x _ t (by omega) (ih (by omega))
    exact actualAnswers_getD M p O x t (by omega)

theorem actualAnswers_consistent (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x : Word) :
    Consistent M p O x (actualAnswers M p O x) := by
  intro t ht
  have hh := actualAnswers_agreement M p O x t (by omega)
  rw [queryAt,stateAt_of_agreement M p O x _ t hh]
  exact actualAnswers_getD M p O x t ht

def accept (M : OTM) (p : Polynomial ℕ) (x a : Word) : Bool :=
  (NativeCPU.outputBody M true (stateAt M p x a (p.eval x.length)).2.1
    (stateAt M p x a (p.eval x.length)).2.2).headD false

theorem accept_iff_of_consistent (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x a : Word)
    (hc : Consistent M p O x a) :
    accept M p x a=true ↔ M.result O x (p.eval x.length)=some true := by
  have hh := agreement_of_consistent M p O x a hc _ le_rfl
  unfold accept
  rw [stateAt_of_agreement M p O x a _ hh]
  change (NativeCPU.outputBody M true (x.length+p.eval x.length+1)
    (NativeCPU.encodeBody M (x.length+p.eval x.length+1) (M.runCfg O x (p.eval x.length)))).headD false=true ↔ _
  rw [NativeCPU.runtime_output M O x (p.eval x.length) true]
  simp only [NativeCPU.nativeOutput,↓reduceIte,List.headD_cons]
  cases he : M.result O x (p.eval x.length) with
  | none => simp
  | some b => cases b <;> simp

theorem result_iff_certificate (M : OTM) (p : Polynomial ℕ) (O : Oracle) (x : Word) :
    M.result O x (p.eval x.length)=some true ↔
      ∃ a : Word,a.length=p.eval x.length ∧ Consistent M p O x a ∧ accept M p x a=true := by
  constructor
  · intro h
    have hc := actualAnswers_consistent M p O x
    exact ⟨actualAnswers M p O x,actualAnswers_length M p O x,hc,
      (accept_iff_of_consistent M p O x _ hc).mpr h⟩
  · rintro ⟨a,ha,hc,haccept⟩
    exact (accept_iff_of_consistent M p O x a hc).mp haccept

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceEncoding
open QAdvFew.PoQOracle
 theorem tup_cons_length (a : Word) (l : List Word) : (tup (a::l)).length=2*a.length+2+(tup l).length := by
   have he : tup (a::l)=a.flatMap (fun b => [true,b]) ++ [false,false] ++ tup l := rfl
   rw [he]
   simp only [List.length_append,List.length_cons,List.length_nil]
   have hh : (a.flatMap fun b => [true,b]).length=2*a.length := by simp [Nat.mul_comm]
   rw [hh]

 theorem tup_pair_length (a b : Word) : (tup [a,b]).length=2*a.length+2*b.length+4 := by
   rw [tup_cons_length,tup_cons_length]
   change _+2+(2*b.length+2+0)=_
   omega

end StudentTeacher976.Adaptivity.AdviceEncoding
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
noncomputable section

def capPoly (M : OTM) (p : Polynomial ℕ) : Polynomial ℕ :=
  200*Polynomial.C (M.k+M.g+10)*(Polynomial.X+p+2)

theorem capPoly_eval (M : OTM) (p : Polynomial ℕ) (x : Word) :
    (capPoly M p).eval x.length=cap M p x := by simp [capPoly,cap]

theorem cap_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (cap M p) encBits encUnary := by
  have hp := ComputableTidilyInPolyTime.unary_eval p
  unfold cap
  fun_prop

theorem encode_poly :
    ComputableTidilyInPolyTime (fun z : Word × Word × ℕ × Word => encode z.1 z.2.1 z.2.2.1 z.2.2.2)
      (encPair encBits (encPair encBits (encPair encUnary encBits))) encBits := by
  have ht : ComputableTidilyInPolyTime (fun z : Word × Word × ℕ × Word => z.2.2.1)
      (encPair encBits (encPair encBits (encPair encUnary encBits))) encUnary := by fun_prop
  have hu : ComputableTidilyInPolyTime (fun z : Word × Word × ℕ × Word => List.replicate z.2.2.1 true)
      (encPair encBits (encPair encBits (encPair encUnary encBits))) encBits := by
    simpa only [encUnary_apply] using ht.encoded
  unfold encode
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem initial_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (fun z : Word × Word => initial M p z.1 z.2)
      (encPair encBits encBits) encBits := by
  have hn := ((NativeCPU.initialState_poly M p).comp (ComputableTidilyInPolyTime.fst encBits encBits)).encoded
  unfold initial
  apply encode_poly.comp (g := fun z : Word × Word =>
    (z.1,z.2,0,NativeCPU.stateEnc M (NativeCPU.initialState M p z.1)))
  fun_prop

theorem step_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (step M p) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have h3 := field_poly 3
  have hd := (NativeCPU.stateDecoder M).computableInPolyTime.tidy.comp h3
  have ha : ComputableTidilyInPolyTime (fun s : Word => (field s 1).getD (field s 2).length false)
      encBits encBool := by fun_prop
  have hv := ((NativeCPU.advanceState_poly M).comp (ha.prod hd)).encoded
  have hc := (cap_poly M p).comp h0
  unfold step
  apply encode_poly.comp (g := fun s : Word =>
    (field s 0,field s 1,(field s 2).length+1,
      (NativeCPU.stateEnc M (NativeCPU.advanceState M ((field s 1).getD (field s 2).length false)
        ((NativeCPU.stateDecoder M).decode (field s 3)))).take (cap M p (field s 0))))
  fun_prop

theorem encode_length (x a : Word) (t : ℕ) (u : Word) :
    (encode x a t u).length=2*x.length+2*a.length+2*t+2*u.length+8 := by
  simp only [encode,AdviceEncoding.tup_cons_length,List.length_replicate]
  change 2*x.length+2+(2*a.length+2+(2*t+2+(2*u.length+2+0)))=_
  omega

theorem step_encode (M : OTM) (p : Polynomial ℕ) (x a : Word) (t : ℕ) (u : Word) :
    step M p (encode x a t u)=encode x a (t+1)
      ((NativeCPU.stateEnc M (NativeCPU.advanceState M (a.getD t false)
        ((NativeCPU.stateDecoder M).decode u))).take (cap M p x)) := by
  simp [step,encode,field,TupleCodec.decode_tup]

theorem initial_state_length (M : OTM) (p : Polynomial ℕ) (x : Word) :
    (NativeCPU.stateEnc M (NativeCPU.initialState M p x)).length≤cap M p x := by
  rw [NativeCPU.runtime_initial M (fun _ => false) p x]
  exact NativeCPU.runtime_state_size M (fun _ => false) x (p.eval x.length) 0 (by omega)

theorem iterate_shape (M : OTM) (p : Polynomial ℕ) (x a : Word) (j : ℕ) :
    ∃ u : Word,u.length≤cap M p x ∧ simulate M p x a j=encode x a j u := by
  induction j with
  | zero => exact ⟨_,initial_state_length M p x,rfl⟩
  | succ j ih =>
    obtain ⟨u,hu,he⟩ := ih
    let v := (NativeCPU.stateEnc M (NativeCPU.advanceState M (a.getD j false)
      ((NativeCPU.stateDecoder M).decode u))).take (cap M p x)
    refine ⟨v,List.length_take_le _ _,?_⟩
    change (step M p)^[j+1] (initial M p x a)=_
    rw [Function.iterate_succ_apply']
    change step M p (simulate M p x a j)=_
    rw [he,step_encode]

def prep (M : OTM) (p : Polynomial ℕ) (s : Word) : ℕ × Word :=
  ((field s 2).length,initial M p (field s 0) (field s 1))

theorem prep_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (prep M p) encBits (encPair encUnary encBits) := by
  have hi := (initial_poly M p).comp ((field_poly 0).prod (field_poly 1))
  have ht : ComputableTidilyInPolyTime (fun s : Word => (field s 2).length) encBits encUnary := by
    have h2 := field_poly 2
    fun_prop
  exact ht.prod hi

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeBatch
 theorem polyEvalMono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
   simp only [Polynomial.eval_eq_sum, Polynomial.sum]
   apply Finset.sum_le_sum
   intro i hi
   exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end StudentTeacher976.Adaptivity.NativeBatch
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
noncomputable section

theorem orbit_bound (M : OTM) (p Q : Polynomial ℕ)
    (hQ : ∀ s : Word,(encPair encUnary encBits (prep M p s)).length≤Q.eval s.length) :
    ∀ s : Word,∀ j≤(prep M p s).1,
      ((step M p)^[j] (prep M p s).2).length≤
        (8*(Q+(capPoly M p).comp Q+1)).eval s.length := by
  intro s j hj
  let x := field s 0
  let a := field s 1
  let K := Q.eval s.length
  have hb := hQ s
  simp only [prep,encPair_apply,List.length_append,length_frame,encUnary_apply,List.length_replicate,encBits_apply] at hb
  have hi := encode_length x a 0 (NativeCPU.stateEnc M (NativeCPU.initialState M p x))
  change (initial M p x a).length=_ at hi
  have hx : x.length≤K := by dsimp [x,a,K] at hi ⊢;omega
  have ha : a.length≤K := by dsimp [x,a,K] at hi ⊢;omega
  have hjK : j≤K := by dsimp [prep,K] at hj ⊢;omega
  have hc : cap M p x≤((capPoly M p).comp Q).eval s.length := by
    rw [Polynomial.eval_comp]
    rw [← capPoly_eval M p x]
    exact NativeBatch.polyEvalMono (capPoly M p) hx
  obtain ⟨u,hu,he⟩ := iterate_shape M p x a j
  change (simulate M p x a j).length≤_
  rw [he,encode_length]
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,Polynomial.eval_one]
  dsimp [K] at hx ha hjK
  nlinarith

def simulateCode (M : OTM) (p : Polynomial ℕ) (s : Word) : Word :=
  simulate M p (field s 0) (field s 1) (field s 2).length

theorem simulateCode_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (simulateCode M p) encBits encBits := by
  obtain ⟨Q,hQ⟩ := (prep_poly M p).polyBounded_length.exists_polynomial
  exact pure_bounded_iteration Word encBits (step M p) (step_poly M p)
    (prep M p) (prep_poly M p) (8*(Q+(capPoly M p).comp Q+1)) (orbit_bound M p Q hQ)

def stateCode (M : OTM) (p : Polynomial ℕ) (s : Word) : NativeCPU.State M :=
  (NativeCPU.stateDecoder M).decode (field (simulateCode M p s) 3)
def queryCode (M : OTM) (p : Polynomial ℕ) (s : Word) : Word :=
  NativeCPU.queryBody M (stateCode M p s).2.1 (stateCode M p s).2.2

theorem stateCode_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (stateCode M p) encBits (NativeCPU.stateEnc M) :=
  (NativeCPU.stateDecoder M).computableInPolyTime.tidy.comp ((field_poly 3).comp (simulateCode_poly M p))

theorem queryCode_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (queryCode M p) encBits encBits := by
  have hs := stateCode_poly M p
  unfold queryCode
  exact (NativeCPU.queryBody_poly M).comp
    ((ComputableTidilyInPolyTime.snd encUnary (encPair encUnary (NativeCPU.bodyEnc M))).comp hs)

theorem queryCode_encoded (M : OTM) (p : Polynomial ℕ) (x a : Word) (t : ℕ) :
    queryCode M p (tup [x,a,List.replicate t true])=queryAt M p x a t := by
  simp [queryCode,stateCode,simulateCode,queryAt,stateAt,field,TupleCodec.decode_tup]

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
noncomputable section

def clockArgument (p : Polynomial ℕ) (s : Word) : Word :=
  tup [field s 0,field s 1,List.replicate (p.eval (field s 0).length) true]

theorem clockArgument_poly (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (clockArgument p) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have ht : ComputableTidilyInPolyTime (fun s : Word => p.eval (field s 0).length) encBits encUnary := by
    have hp := ComputableTidilyInPolyTime.unary_eval p
    fun_prop
  have hw : ComputableTidilyInPolyTime (fun s : Word => List.replicate (p.eval (field s 0).length) true)
      encBits encBits := by simpa only [encUnary_apply] using ht.encoded
  unfold clockArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

def acceptCode (M : OTM) (p : Polynomial ℕ) (s : Word) : Bool :=
  (NativeCPU.outputBody M true (stateCode M p (clockArgument p s)).2.1
    (stateCode M p (clockArgument p s)).2.2).headD false

theorem acceptCode_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (acceptCode M p) encBits encBool := by
  have hs := (stateCode_poly M p).comp (clockArgument_poly p)
  have hp := (ComputableTidilyInPolyTime.snd encUnary (encPair encUnary (NativeCPU.bodyEnc M))).comp hs
  have hout := (NativeCPU.outputBody_poly M true).comp hp
  exact (ComputableTidilyInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hout

theorem acceptCode_encoded (M : OTM) (p : Polynomial ℕ) (x a : Word) :
    acceptCode M p (tup [x,a])=accept M p x a := by
  simp [acceptCode,clockArgument,stateCode,simulateCode,accept,stateAt,field,TupleCodec.decode_tup]

theorem query_bound (M : OTM) (p : Polynomial ℕ) :
    ∃ B : Polynomial ℕ,∀ x a : Word,a.length=p.eval x.length →
      ∀ t<p.eval x.length,(queryAt M p x a t).length≤B.eval x.length := by
  obtain ⟨Q,hQ⟩ := (queryCode_poly M p).polyBounded_length.exists_polynomial
  simp only [encBits_apply] at hQ
  let A : Polynomial ℕ := 2*Polynomial.X+4*p+6
  refine ⟨Q.comp A,?_⟩
  intro x a ha t ht
  have hs := hQ (tup [x,a,List.replicate t true])
  rw [queryCode_encoded] at hs
  have hlen : (tup [x,a,List.replicate t true]).length≤A.eval x.length := by
    simp only [AdviceEncoding.tup_cons_length,List.length_replicate]
    change 2*x.length+2+(2*a.length+2+(2*t+2+0))≤_
    simp only [A,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    omega
  exact hs.trans (by simpa only [Polynomial.eval_comp] using NativeBatch.polyEvalMono Q hlen)

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

/-- One quantified block, using the same polarity convention as AltLen. -/
def Q (b : Bool) (α : Type) (P : α → Prop) : Prop :=
  if b then ∃ x,P x else ∀ x,P x

theorem q_surjective (b : Bool) {α β : Type} (f : α → β) (hf : Function.Surjective f)
    (P : β → Prop) : Q b α (fun x => P (f x)) ↔ Q b β P := by
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    exact ⟨fun h y => let ⟨x,hx⟩ := hf y; hx ▸ h x,fun h x => h (f x)⟩
  | true =>
    simp only [Q,↓reduceIte]
    constructor
    · exact fun ⟨x,hx⟩ => ⟨f x,hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨x,hy⟩

theorem q_forall_product (b : Bool) {J : Type} (X : J → Type)
    (hne : ∀ j,Nonempty (X j)) (P : ∀ j,X j → Prop) :
    (∀ j,Q b (X j) (P j)) ↔ Q b (∀ j,X j) (fun f => ∀ j,P j (f j)) := by
  classical
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    constructor
    · exact fun h f j => h j (f j)
    · intro h j x
      let f : ∀ k,X k := fun k => if hk : k=j then hk.symm ▸ x else Classical.choice (hne k)
      simpa [f] using h f j
  | true =>
    simp only [Q,↓reduceIte]
    constructor
    · intro h
      choose f hf using h
      exact ⟨f,hf⟩
    · exact fun ⟨f,hf⟩ j => ⟨f j,hf j⟩

abbrev ExactWord (n : ℕ) := {w : Word // w.length=n}

def defaultWord (n : ℕ) : ExactWord n := ⟨List.replicate n false,by simp⟩

def pack {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (v : ∀ j,ExactWord (a j)) : Word :=
  (List.ofFn (fun j => (v j).val ++ List.replicate (B-a j) false)).flatten

theorem padded_length {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) (j : Fin N) :
    ((v j).val ++ List.replicate (B-a j) false).length=B := by
  simp only [List.length_append,List.length_replicate,(v j).property]
  have hj := hab j
  omega

theorem pack_length {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) : (pack a B v).length=N*B := by
  simp only [pack,List.length_flatten,List.map_ofFn]
  change (List.ofFn (fun j : Fin N => ((v j).val ++ List.replicate (B-a j) false).length)).sum=N*B
  simp_rw [padded_length a B hab v]
  simp

private theorem chunk_flatten (X : List Word) (B j : ℕ) (hj : j<X.length)
    (hlen : ∀ w∈X,w.length=B) :
    (X.flatten.drop (j*B)).take B=X.getD j [] := by
  induction X generalizing j with
  | nil => simp at hj
  | cons a X ih =>
    have ha := hlen a List.mem_cons_self
    cases j with
    | zero => simpa [ha] using (show ((a++X.flatten).take a.length)=a by simp)
    | succ j =>
      have hh := ih j (by simpa using hj) (fun w hw => hlen w (List.mem_cons_of_mem a hw))
      have he : a.drop (j*B+B)=[] := List.drop_eq_nil_iff.mpr (by omega)
      simpa [Nat.succ_mul,List.drop_append,ha,Nat.add_sub_cancel,he] using hh

theorem project_pack {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) (j : Fin N) :
    ((pack a B v).drop (j.val*B)).take (a j)=(v j).val := by
  have hh := chunk_flatten
    (List.ofFn (fun k => (v k).val ++ List.replicate (B-a k) false)) B j.val
    (by simpa using j.isLt) (by
      intro w hw
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hw
      exact padded_length a B hab v k)
  have hd : (List.ofFn (fun k => (v k).val ++ List.replicate (B-a k) false)).getD j.val []=
      (v j).val ++ List.replicate (B-a j) false := by
    rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
    simp
  rw [hd] at hh
  have ht := congrArg (List.take (a j)) hh
  simp only [List.take_take,Nat.min_eq_left (hab j)] at ht
  simpa only [pack,← (v j).property,List.take_left] using ht

def project {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (w : ExactWord (N*B)) (j : Fin N) : ExactWord (a j) :=
  ⟨(w.val.drop (j.val*B)).take (a j),by
    have hh : (j.val+1)*B≤N*B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
    simp only [List.length_take,List.length_drop,w.property]
    apply Nat.min_eq_left
    have hj := hab j
    have hh' : j.val*B+B≤N*B := by simpa [Nat.add_mul] using hh
    omega⟩

theorem project_surjective {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B) :
    Function.Surjective (project a B hab) := by
  intro v
  refine ⟨⟨pack a B v,pack_length a B hab v⟩,?_⟩
  funext j
  apply Subtype.ext
  exact project_pack a B hab v j

theorem word_quantifier_product {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (b : Bool) (P : ∀ j,ExactWord (a j) → Prop) :
    (∀ j,Q b (ExactWord (a j)) (P j)) ↔
      Q b (ExactWord (N*B)) (fun w => ∀ j,P j (project a B hab w j)) := by
  exact (q_forall_product b _ (fun j => ⟨defaultWord (a j)⟩) P).trans
    (q_surjective b (project a B hab) (project_surjective a B hab) (fun v => ∀ j,P j (v j))).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

 theorem q_congr (b : Bool) {α : Type} (P P' : α → Prop) (h : ∀ x,P x↔P' x) :
     Q b α P ↔ Q b α P' := by
   cases b <;> simp only [Q,Bool.false_eq_true,↓reduceIte]
   · exact forall_congr' h
   · exact exists_congr h

 theorem altLen_cons_Q (n : ℕ) (ns : List ℕ) (b : Bool) (P : List Word → Prop) :
     AvgPHETH.AltLen (n::ns) b P ↔
       Q b (ExactWord n) (fun w => AvgPHETH.AltLen ns (!b) (fun ws => P (w.val::ws))) := by
   cases b with
   | false =>
     simp only [AvgPHETH.AltLen,Q,Bool.false_eq_true,↓reduceIte,Bool.not_false]
     exact ⟨fun h w => h w.val w.property,fun h w hw => h ⟨w,hw⟩⟩
   | true =>
     simp only [AvgPHETH.AltLen,Q,↓reduceIte,Bool.not_true]
     exact ⟨fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩,h⟩,fun ⟨w,h⟩ => ⟨w.val,w.property,h⟩⟩

def projectMoves (bs : List ℕ) (ys : List Word) (j : ℕ) : List Word :=
  List.zipWith (fun B w => (w.drop (j*B)).take B) bs ys

theorem altLen_forall_fin (N : ℕ) (bs : List ℕ) (b : Bool) (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen bs b (V j)) ↔
      AvgPHETH.AltLen (bs.map (fun B => N*B)) b
        (fun ys => ∀ j,V j (projectMoves bs ys j.val)) := by
  induction bs generalizing b V with
  | nil => simp [AvgPHETH.AltLen,projectMoves]
  | cons B bs ih =>
    let a : Fin N → ℕ := fun _ => B
    have hab : ∀ j,a j≤B := fun _ => le_rfl
    calc
      (∀ j,AvgPHETH.AltLen (B::bs) b (V j)) ↔
          ∀ j,Q b (ExactWord B)
            (fun w => AvgPHETH.AltLen bs (!b) (fun xs => V j (w.val::xs))) :=
        forall_congr' (fun j => altLen_cons_Q B bs b (V j))
      _ ↔ Q b (ExactWord (N*B)) (fun w => ∀ j,
          AvgPHETH.AltLen bs (!b) (fun xs => V j ((project a B hab w j).val::xs))) :=
        word_quantifier_product a B hab b _
      _ ↔ Q b (ExactWord (N*B)) (fun w =>
          AvgPHETH.AltLen (bs.map (fun B => N*B)) (!b)
            (fun xs => ∀ j,V j ((project a B hab w j).val::projectMoves bs xs j.val))) :=
        q_congr b _ _ (fun w => ih (!b) (fun j xs => V j ((project a B hab w j).val::xs)))
      _ ↔ AvgPHETH.AltLen ((B::bs).map (fun B => N*B)) b
          (fun ys => ∀ j,V j (projectMoves (B::bs) ys j.val)) := by
        simpa only [List.map_cons,projectMoves,List.zipWith_cons_cons,project,a] using
          (altLen_cons_Q (N*B) (bs.map (fun B => N*B)) b
            (fun ys => ∀ j,V j (projectMoves (B::bs) ys j.val))).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity
private theorem extend_word (n m : ℕ) (hnm : n ≤ m) (u : Word) (hu : u.length = n) :
    ∃ w : Word, w.length = m ∧ w.take n = u := by
  refine ⟨u ++ List.replicate (m - n) false, ?_, ?_⟩
  · simp [hu]; omega
  · rw [← hu, List.take_left]

 theorem altLen_trim {short long : List ℕ} (hrel : List.Forall₂ (· ≤ ·) short long)
    (start : Bool) (P : List Word → Prop) :
    AvgPHETH.AltLen long start
        (fun ys => P (List.zipWith (fun n w => w.take n) short ys)) ↔
      AvgPHETH.AltLen short start P := by
  induction hrel generalizing start P with
  | nil => rfl
  | @cons n m ns ms hnm htail ih =>
    cases start with
    | true =>
      change (∃ w : Word, w.length = m ∧ AvgPHETH.AltLen ms false
        (fun ys => P (w.take n :: List.zipWith (fun n w => w.take n) ns ys))) ↔
        ∃ u : Word, u.length = n ∧ AvgPHETH.AltLen ns false (fun ys => P (u :: ys))
      constructor
      · rintro ⟨w, hw, hrec⟩
        refine ⟨w.take n, by simp [hw, Nat.min_eq_left hnm], ?_⟩
        exact (ih false (fun ys => P (w.take n :: ys))).mp hrec
      · rintro ⟨u, hu, hrec⟩
        obtain ⟨w, hw, ht⟩ := extend_word n m hnm u hu
        refine ⟨w, hw, ?_⟩
        rw [ht]
        exact (ih false (fun ys => P (u :: ys))).mpr hrec
    | false =>
      change (∀ w : Word, w.length = m → AvgPHETH.AltLen ms true
        (fun ys => P (w.take n :: List.zipWith (fun n w => w.take n) ns ys))) ↔
        ∀ u : Word, u.length = n → AvgPHETH.AltLen ns true (fun ys => P (u :: ys))
      constructor
      · intro h u hu
        obtain ⟨w, hw, ht⟩ := extend_word n m hnm u hu
        have hrec := h w hw
        rw [ht] at hrec
        exact (ih true (fun ys => P (u :: ys))).mp hrec
      · intro h w hw
        have hrec := h (w.take n) (by simp [hw, Nat.min_eq_left hnm])
        exact (ih true (fun ys => P (w.take n :: ys))).mpr hrec


end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

theorem altLen_forall_fin_padded (N : ℕ) (short : Fin N → List ℕ) (long : List ℕ)
    (hrel : ∀ j,List.Forall₂ (·≤·) (short j) long) (b : Bool)
    (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen (short j) b (V j)) ↔
      AvgPHETH.AltLen (long.map (fun B => N*B)) b
        (fun ys => ∀ j,V j (List.zipWith (fun n w => w.take n) (short j)
          (projectMoves long ys j.val))) := by
  exact (forall_congr' (fun j => (altLen_trim (hrel j) b (V j)).symm)).trans
    (altLen_forall_fin N long b (fun j ws =>
      V j (List.zipWith (fun n w => w.take n) (short j) ws)))

theorem q_pair (b : Bool) {α β : Type} (P : α → β → Prop) :
    Q b α (fun x => Q b β (P x)) ↔ Q b (α×β) (fun p => P p.1 p.2) := by
  cases b <;> simp [Q]

def splitWord (A B : ℕ) (w : ExactWord (A+B)) : ExactWord A × ExactWord B :=
  (⟨w.val.take A,by simp [List.length_take,w.property]⟩,
   ⟨w.val.drop A,by simp [List.length_drop,w.property]⟩)

theorem splitWord_surjective (A B : ℕ) : Function.Surjective (splitWord A B) := by
  rintro ⟨u,v⟩
  refine ⟨⟨u.val++v.val,by simp [u.property,v.property]⟩,?_⟩
  apply Prod.ext <;> apply Subtype.ext
  · simp [splitWord,← u.property,List.take_left]
  · simp [splitWord,← u.property,List.drop_left]

theorem q_merge_words (b : Bool) (A B : ℕ) (P : ExactWord A → ExactWord B → Prop) :
    Q b (ExactWord A) (fun u => Q b (ExactWord B) (P u)) ↔
      Q b (ExactWord (A+B)) (fun w => P (splitWord A B w).1 (splitWord A B w).2) := by
  exact (q_pair b P).trans (q_surjective b (splitWord A B) (splitWord_surjective A B)
    (fun p => P p.1 p.2)).symm

theorem altLen_merge_first_block (b : Bool) (A B : ℕ) (bs : List ℕ)
    (P : ExactWord A → List Word → Prop) :
    Q b (ExactWord A) (fun u => AvgPHETH.AltLen (B::bs) b (P u)) ↔
      Q b (ExactWord (A+B)) (fun w => AvgPHETH.AltLen bs (!b)
        (fun ys => P (splitWord A B w).1 ((splitWord A B w).2.val::ys))) := by
  exact (q_congr b _ _ (fun u => altLen_cons_Q B bs b (P u))).trans
    (q_merge_words b A B (fun u v => AvgPHETH.AltLen bs (!b) (fun ys => P u (v.val::ys))))

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

theorem altLen_dual (ls : List ℕ) (b : Bool) (V : List Word → Prop) :
    (¬AvgPHETH.AltLen ls b V) ↔ AvgPHETH.AltLen ls (!b) (fun ys => ¬V ys) := by
  classical
  induction ls generalizing b V with
  | nil => simp [AvgPHETH.AltLen]
  | cons n ns ih =>
    cases b with
    | false =>
      simp only [AvgPHETH.AltLen,Bool.not_false,not_forall,exists_prop]
      apply exists_congr
      intro w
      apply and_congr_right
      intro hw
      exact ih true _
    | true =>
      simp only [AvgPHETH.AltLen,Bool.not_true,not_exists,not_and]
      apply forall_congr'
      intro w
      apply imp_congr_right
      intro hw
      exact ih false _

theorem altLen_zero_head (ls : List ℕ) (b : Bool) (V : List Word → Prop) :
    AvgPHETH.AltLen (0::ls) b (fun ys => V ys.tail) ↔ AvgPHETH.AltLen ls (!b) V := by
  cases b <;> simp [AvgPHETH.AltLen]

theorem altLen_zero_tail (ls : List ℕ) (b : Bool) (V : List Word → Prop) :
    AvgPHETH.AltLen (ls++[0]) b (fun ys => V (ys.take ls.length)) ↔
      AvgPHETH.AltLen ls b V := by
  induction ls generalizing b V with
  | nil => cases b <;> simp [AvgPHETH.AltLen]
  | cons n ns ih =>
    cases b <;> simp only [List.cons_append,List.length_cons,AvgPHETH.AltLen]
    · apply forall_congr'
      intro w
      apply imp_congr_right
      intro hw
      simpa only [List.take_succ_cons] using ih true (fun ys => V (w::ys))
    · apply exists_congr
      intro w
      apply and_congr_right
      intro hw
      simpa only [List.take_succ_cons] using ih false (fun ys => V (w::ys))

def verdictLengths (ms : List ℕ) (answer : Bool) : List ℕ :=
  if answer then ms++[0] else 0::ms

def verdictMatrix (ms : List ℕ) (answer : Bool) (V : List Word → Prop) (ys : List Word) : Prop :=
  if answer then V (ys.take ms.length) else ¬V ys.tail

theorem correct_response (ms : List ℕ) (answer : Bool) (V : List Word → Prop) :
    (AvgPHETH.AltLen ms true V ↔ answer=true) ↔
      AvgPHETH.AltLen (verdictLengths ms answer) true (verdictMatrix ms answer V) := by
  cases answer with
  | false =>
    simp only [Bool.false_eq_true,iff_false,verdictLengths,verdictMatrix,↓reduceIte]
    change (¬AvgPHETH.AltLen ms true V) ↔
      AvgPHETH.AltLen (0::ms) true (fun ys => ¬V ys.tail)
    exact (altLen_dual ms true V).trans (altLen_zero_head ms true (fun ys => ¬V ys)).symm
  | true =>
    simp only [iff_true,verdictLengths,verdictMatrix,↓reduceIte]
    change AvgPHETH.AltLen ms true V ↔
      AvgPHETH.AltLen (ms++[0]) true (fun ys => V (ys.take ms.length))
    exact (altLen_zero_tail ms true V).symm

theorem widths_bound (ms : List ℕ) (B : ℕ) (h : ∀ n∈ms,n≤B) :
    List.Forall₂ (·≤·) ms (List.replicate ms.length B) := by
  induction ms with
  | nil => exact .nil
  | cons n ns ih =>
    exact .cons (h n List.mem_cons_self) (ih (fun m hm => h m (List.mem_cons_of_mem n hm)))

theorem verdictLengths_length (ms : List ℕ) (answer : Bool) :
    (verdictLengths ms answer).length=ms.length+1 := by
  cases answer <;> simp [verdictLengths]

theorem verdictLengths_bound (ms : List ℕ) (answer : Bool) (B : ℕ)
    (h : ∀ n∈ms,n≤B) :
    List.Forall₂ (·≤·) (verdictLengths ms answer) (List.replicate (ms.length+1) B) := by
  have hw := widths_bound ms B h
  cases answer with
  | false => simpa [verdictLengths,List.replicate_succ] using List.Forall₂.cons (Nat.zero_le B) hw
  | true =>
    rw [← verdictLengths_length ms true]
    apply widths_bound (verdictLengths ms true) B
    intro n hn
    simp only [verdictLengths,↓reduceIte,List.mem_append,List.mem_singleton] at hn
    rcases hn with hn | rfl
    · exact h n hn
    · exact Nat.zero_le B

theorem batch_correct_responses (N i B : ℕ) (ms : Fin N → List ℕ)
    (hlen : ∀ j,(ms j).length=i) (hbound : ∀ j n,n∈ms j → n≤B)
    (answer : Fin N → Bool) (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen (ms j) true (V j) ↔ answer j=true) ↔
      AvgPHETH.AltLen (List.replicate (i+1) (N*B)) true
        (fun ys => ∀ j,verdictMatrix (ms j) (answer j) (V j)
          (List.zipWith (fun n w => w.take n) (verdictLengths (ms j) (answer j))
            (projectMoves (List.replicate (i+1) B) ys j.val))) := by
  have hh := altLen_forall_fin_padded N (fun j => verdictLengths (ms j) (answer j))
    (List.replicate (i+1) B) (fun j => by
      simpa only [hlen j] using verdictLengths_bound (ms j) (answer j) B (hbound j)) true
    (fun j => verdictMatrix (ms j) (answer j) (V j))
  exact (forall_congr' (fun j => correct_response (ms j) (answer j) (V j))).trans
    (by simpa only [List.map_replicate] using hh)

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM
open QuantifierProduct
noncomputable section

def widthSum (ps : List (Polynomial ℕ)) : Polynomial ℕ := ps.sum
def commonBound (ps : List (Polynomial ℕ)) (Q : Polynomial ℕ) : Polynomial ℕ := (widthSum ps).comp Q

theorem eval_le_widthSum (ps : List (Polynomial ℕ)) (q : Polynomial ℕ) (hq : q∈ps) (n : ℕ) :
    q.eval n≤(widthSum ps).eval n := by
  induction ps with
  | nil => simp at hq
  | cons r rs ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [widthSum]
    · have hh := ih hq
      simp only [widthSum,List.sum_cons,Polynomial.eval_add]
      exact hh.trans (Nat.le_add_left _ _)

theorem commonBound_le (ps : List (Polynomial ℕ)) (Q : Polynomial ℕ)
    (q : Polynomial ℕ) (hq : q∈ps) (x z : Word) (hz : z.length≤Q.eval x.length) :
    q.eval z.length≤(commonBound ps Q).eval x.length := by
  exact (eval_le_widthSum ps q hq z.length).trans
    (by simpa only [commonBound,Polynomial.eval_comp] using NativeBatch.polyEvalMono (widthSum ps) hz)

def queryWidths (ps : List (Polynomial ℕ)) (M : OTM) (p : Polynomial ℕ) (x a : Word) (t : ℕ) : List ℕ :=
  ps.map (fun q => q.eval (queryAt M p x a t).length)

def sourcePredicate (V : OTM) (clock : Polynomial ℕ) (q : Word) (ys : List Word) : Prop :=
  V.result (fun _ => false) (tup (q::ys)) (clock.eval (tup (q::ys)).length)=some true

def answerMatrix (V : OTM) (clock : Polynomial ℕ) (ps : List (Polynomial ℕ))
    (M : OTM) (p Q : Polynomial ℕ) (x a : Word) (ys : List Word) : Prop :=
  ∀ j : Fin (p.eval x.length),
    verdictMatrix (queryWidths ps M p x a j.val) (a.getD j.val false)
      (sourcePredicate V clock (queryAt M p x a j.val))
      (List.zipWith (fun n w => w.take n)
        (verdictLengths (queryWidths ps M p x a j.val) (a.getD j.val false))
        (projectMoves (List.replicate (ps.length+1) ((commonBound ps Q).eval x.length)) ys j.val))

theorem bool_agreement (v w : Bool) : (v=w) ↔ ((w=true) ↔ v=true) := by
  cases v <;> cases w <;> decide

theorem consistent_iff_alternation (V : OTM) (clock : Polynomial ℕ) (ps : List (Polynomial ℕ))
    (O : Oracle)
    (hO : ∀ q : Word,O q=true ↔ AvgPHETH.AltLen (ps.map (fun b => b.eval q.length)) true
      (sourcePredicate V clock q))
    (M : OTM) (p Q : Polynomial ℕ) (x a : Word)
    (hQ : ∀ t<p.eval x.length,(queryAt M p x a t).length≤Q.eval x.length) :
    Consistent M p O x a ↔
      AvgPHETH.AltLen (List.replicate (ps.length+1)
        (p.eval x.length*(commonBound ps Q).eval x.length)) true
        (answerMatrix V clock ps M p Q x a) := by
  have hwidth : ∀ (j : Fin (p.eval x.length)) n,n∈queryWidths ps M p x a j.val →
      n≤(commonBound ps Q).eval x.length := by
    intro j n hn
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hn
    exact commonBound_le ps Q b hb x (queryAt M p x a j.val) (hQ j.val j.isLt)
  have hb := batch_correct_responses (p.eval x.length) ps.length ((commonBound ps Q).eval x.length)
    (fun j => queryWidths ps M p x a j.val) (fun j => by simp [queryWidths]) hwidth
    (fun j => a.getD j.val false) (fun j => sourcePredicate V clock (queryAt M p x a j.val))
  have hp : Consistent M p O x a ↔ ∀ j : Fin (p.eval x.length),
      AvgPHETH.AltLen (queryWidths ps M p x a j.val) true
        (sourcePredicate V clock (queryAt M p x a j.val)) ↔ a.getD j.val false=true := by
    have hpoint (j : Fin (p.eval x.length)) :
        (a.getD j.val false=O (queryAt M p x a j.val)) ↔
          (AvgPHETH.AltLen (queryWidths ps M p x a j.val) true
            (sourcePredicate V clock (queryAt M p x a j.val)) ↔ a.getD j.val false=true) :=
      (bool_agreement _ _).trans (iff_congr (hO (queryAt M p x a j.val)) Iff.rfl)
    constructor
    · exact fun h j => (hpoint j).mp (h j.val j.isLt)
    · exact fun h t ht => (hpoint ⟨t,ht⟩).mpr (h ⟨t,ht⟩)
  exact hp.trans hb

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

theorem q_and (b : Bool) {α : Type} (hne : Nonempty α) (P : Prop) (R : α → Prop) :
    Q b α (fun x => P∧R x) ↔ P∧Q b α R := by
  classical
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    exact ⟨fun h => ⟨(h (Classical.choice hne)).1,fun x => (h x).2⟩,
      fun ⟨hP,hR⟩ x => ⟨hP,hR x⟩⟩
  | true =>
    simp only [Q,↓reduceIte]
    exact ⟨fun ⟨x,hP,hR⟩ => ⟨hP,x,hR⟩,fun ⟨hP,x,hR⟩ => ⟨x,hP,hR⟩⟩

theorem altLen_and (ls : List ℕ) (b : Bool) (P : Prop) (V : List Word → Prop) :
    AvgPHETH.AltLen ls b (fun ys => P∧V ys) ↔ P∧AvgPHETH.AltLen ls b V := by
  induction ls generalizing b V with
  | nil => rfl
  | cons n ns ih =>
    calc
      AvgPHETH.AltLen (n::ns) b (fun ys => P∧V ys) ↔
          Q b (ExactWord n) (fun w => AvgPHETH.AltLen ns (!b) (fun ys => P∧V (w.val::ys))) :=
        altLen_cons_Q n ns b _
      _ ↔ Q b (ExactWord n) (fun w => P∧AvgPHETH.AltLen ns (!b) (fun ys => V (w.val::ys))) :=
        q_congr b _ _ (fun w => ih (!b) (fun ys => V (w.val::ys)))
      _ ↔ P∧Q b (ExactWord n) (fun w => AvgPHETH.AltLen ns (!b) (fun ys => V (w.val::ys))) :=
        q_and b ⟨defaultWord n⟩ P _
      _ ↔ P∧AvgPHETH.AltLen (n::ns) b V := and_congr Iff.rfl (altLen_cons_Q n ns b V).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM QuantifierProduct
noncomputable section

def blockPolynomial (ps : List (Polynomial ℕ)) (p Q : Polynomial ℕ) : Polynomial ℕ :=
  p*commonBound ps Q

def answerPolynomials (ps : List (Polynomial ℕ)) (p Q : Polynomial ℕ) : List (Polynomial ℕ) :=
  (p+blockPolynomial ps p Q)::List.replicate ps.length (blockPolynomial ps p Q)

def mergedMatrix (V : OTM) (clock : Polynomial ℕ) (ps : List (Polynomial ℕ))
    (M : OTM) (p Q : Polynomial ℕ) (x : Word) (ys : List Word) : Prop :=
  let w := ys.headD []
  let a := w.take (p.eval x.length)
  accept M p x a=true ∧ answerMatrix V clock ps M p Q x a ((w.drop (p.eval x.length))::ys.tail)

theorem answerPolynomials_length (ps : List (Polynomial ℕ)) (p Q : Polynomial ℕ) :
    (answerPolynomials ps p Q).length=ps.length+1 := by simp [answerPolynomials]

theorem result_iff_normal_form (V : OTM) (clock : Polynomial ℕ) (ps : List (Polynomial ℕ))
    (O : Oracle)
    (hO : ∀ q : Word,O q=true ↔ AvgPHETH.AltLen (ps.map (fun b => b.eval q.length)) true
      (sourcePredicate V clock q))
    (M : OTM) (p Q : Polynomial ℕ)
    (hQ : ∀ x a : Word,a.length=p.eval x.length →
      ∀ t<p.eval x.length,(queryAt M p x a t).length≤Q.eval x.length) (x : Word) :
    M.result O x (p.eval x.length)=some true ↔
      AvgPHETH.AltLen ((answerPolynomials ps p Q).map (fun b => b.eval x.length)) true
        (mergedMatrix V clock ps M p Q x) := by
  let T := p.eval x.length
  let S := T*(commonBound ps Q).eval x.length
  let P : ExactWord T → List Word → Prop := fun a ys =>
    accept M p x a.val=true ∧ answerMatrix V clock ps M p Q x a.val ys
  have hp : (answerPolynomials ps p Q).map (fun b => b.eval x.length)=
      (T+S)::List.replicate ps.length S := by
    simp [answerPolynomials,blockPolynomial,T,S]
  rw [hp]
  have hcert := result_iff_certificate M p O x
  have hconvert : (∃ a : Word,a.length=T ∧ Consistent M p O x a ∧ accept M p x a=true) ↔
      QuantifierProduct.Q true (ExactWord T) (fun a => AvgPHETH.AltLen (S::List.replicate ps.length S) true (P a)) := by
    have hpoint (a : ExactWord T) :
        (Consistent M p O x a.val ∧ accept M p x a.val=true) ↔
          AvgPHETH.AltLen (S::List.replicate ps.length S) true (P a) := by
      have hc := consistent_iff_alternation V clock ps O hO M p Q x a.val (hQ x a.val a.property)
      have hh := (and_comm (a := Consistent M p O x a.val) (b := accept M p x a.val=true)).trans
        ((and_congr Iff.rfl hc).trans (altLen_and _ true (accept M p x a.val=true)
          (answerMatrix V clock ps M p Q x a.val)).symm)
      simpa only [List.replicate_succ,P,S,T] using hh
    constructor
    · rintro ⟨a,ha,hc,hacc⟩
      exact ⟨⟨a,ha⟩,(hpoint ⟨a,ha⟩).mp ⟨hc,hacc⟩⟩
    · rintro ⟨a,ha⟩
      exact ⟨a.val,a.property,(hpoint a).mpr ha⟩
  have hmerge := altLen_merge_first_block true T S (List.replicate ps.length S) P
  have hlast : QuantifierProduct.Q true (ExactWord (T+S))
      (fun w => AvgPHETH.AltLen (List.replicate ps.length S) false
        (fun ys => P (splitWord T S w).1 ((splitWord T S w).2.val::ys))) ↔
      AvgPHETH.AltLen ((T+S)::List.replicate ps.length S) true
        (mergedMatrix V clock ps M p Q x) := by
    simpa only [P,splitWord,mergedMatrix,List.headD_cons,List.tail_cons,Bool.not_true,T] using
      (altLen_cons_Q (T+S) (List.replicate ps.length S) true
        (mergedMatrix V clock ps M p Q x)).symm
  exact hcert.trans (hconvert.trans (hmerge.trans hlast))

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM QuantifierProduct
noncomputable section

def widths (ps : List (Polynomial ℕ)) (q : Word) : List ℕ := ps.map (fun b => b.eval q.length)

theorem widths_poly (ps : List (Polynomial ℕ)) :
    ComputableTidilyInPolyTime (widths ps) encBits (encList encUnary) := by
  apply ComputableTidilyInPolyTime.mapConst
  intro b hb
  exact (ComputableTidilyInPolyTime.unary_eval b).comp ComputableTidilyInPolyTime.length_bits

theorem verdictLengths_poly :
    ComputableTidilyInPolyTime (fun z : List ℕ × Bool => verdictLengths z.1 z.2)
      (encPair (encList encUnary) encBool) (encList encUnary) := by
  unfold verdictLengths
  fun_prop

def cutData (z : List ℕ × List Word) : List Word :=
  List.zipWith (fun n w => w.take n) z.1 z.2

theorem cutData_poly :
    ComputableTidilyInPolyTime cutData (encPair (encList encUnary) (encList encBits)) (encList encBits) := by
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × Word => p.2.take p.1)
      (encPair encUnary encBits) encBits := by fun_prop
  have hh := (ComputableTidilyInPolyTime.map ht).comp (ComputableTidilyInPolyTime.zip encUnary encBits)
  simp only [Function.comp_def,List.map_zip_eq_zipWith] at hh
  have he : Function.curry (fun p : ℕ × Word => p.2.take p.1)=(fun n w => w.take n) := rfl
  rw [he] at hh
  exact hh

def projectData (z : List ℕ × List Word × ℕ) : List Word := projectMoves z.1 z.2.1 z.2.2

theorem projectData_poly :
    ComputableTidilyInPolyTime projectData
      (encPair (encList encUnary) (encPair (encList encBits) encUnary)) (encList encBits) := by
  have hz : ComputableTidilyInPolyTime (fun z : List ℕ × List Word × ℕ => z.1.zip z.2.1)
      (encPair (encList encUnary) (encPair (encList encBits) encUnary))
      (encList (encPair encUnary encBits)) := by fun_prop
  have hh := ComputableTidilyInPolyTime.mapWithInput hz
    (f := fun (z : List ℕ × List Word × ℕ) (r : ℕ × Word) => (r.2.drop (z.2.2*r.1)).take r.1)
    (by fun_prop)
  simp only [List.map_zip_eq_zipWith] at hh
  have he (z : List ℕ × List Word × ℕ) :
      Function.curry (fun r : ℕ × Word => (r.2.drop (z.2.2*r.1)).take r.1)=
        (fun B w => (w.drop (z.2.2*B)).take B) := rfl
  simp_rw [he] at hh
  exact hh

def checkData (F : Word → Bool) (n : ℕ) (z : Word × Bool × List Word) : Bool :=
  if z.2.1 then F (tup (z.1::z.2.2.take n)) else !(F (tup (z.1::z.2.2.tail)))

theorem checkData_poly (F : Word → Bool) (hF : ComputableTidilyInPolyTime F encBits encBool) (n : ℕ) :
    ComputableTidilyInPolyTime (checkData F n)
      (encPair encBits (encPair encBool (encList encBits))) encBool := by
  have hp : ComputableTidilyInPolyTime (fun z : Word × Bool × List Word => tup (z.1::z.2.2.take n))
      (encPair encBits (encPair encBool (encList encBits))) encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  have hn : ComputableTidilyInPolyTime (fun z : Word × Bool × List Word => tup (z.1::z.2.2.tail))
      (encPair encBits (encPair encBool (encList encBits))) encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold checkData
  apply (ComputableTidilyInPolyTime.fst encBool (encList encBits)).comp
    (ComputableTidilyInPolyTime.snd encBits (encPair encBool (encList encBits))) |>.cond
  · exact hF.comp hp
  · exact ComputableTidilyInPolyTime.bool_not.comp (hF.comp hn)

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM QuantifierProduct
open AdviceTeacherData (field field_poly)
noncomputable section

def certificate (p : Polynomial ℕ) (s : Word) : Word := (field s 1).take (p.eval (field s 0).length)
def remainingMoves (p : Polynomial ℕ) (s : Word) : List Word :=
  (field s 1).drop (p.eval (field s 0).length)::(TupleCodec.decodeTuple s).drop 2

def queryArgument (p : Polynomial ℕ) (z : Word × ℕ) : Word :=
  tup [field z.1 0,certificate p z.1,List.replicate z.2 true]
def queryData (M : OTM) (p : Polynomial ℕ) (z : Word × ℕ) : Word := queryCode M p (queryArgument p z)
def bitData (p : Polynomial ℕ) (z : Word × ℕ) : Bool := (certificate p z.1).getD z.2 false

def blocksData (ps : List (Polynomial ℕ)) (p R : Polynomial ℕ) (z : Word × ℕ) : List Word :=
  projectData (List.replicate (ps.length+1) ((commonBound ps R).eval (field z.1 0).length),
    remainingMoves p z.1,z.2)
def cutsData (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ) (z : Word × ℕ) : List Word :=
  cutData (verdictLengths (widths ps (queryData M p z)) (bitData p z),blocksData ps p R z)
def eachCheck (F : Word → Bool) (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ)
    (z : Word × ℕ) : Bool := checkData F ps.length (queryData M p z,bitData p z,cutsData ps M p R z)
def matrixCPU (F : Word → Bool) (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ) (s : Word) : Bool :=
  acceptCode M p (tup [field s 0,certificate p s]) &&
    (List.range (p.eval (field s 0).length)).all (fun j => eachCheck F ps M p R (s,j))

theorem certificate_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (certificate p) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp := ComputableTidilyInPolyTime.unary_eval p
  unfold certificate
  fun_prop

theorem remainingMoves_poly (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (remainingMoves p) encBits (encList encBits) := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp := ComputableTidilyInPolyTime.unary_eval p
  have hd := TupleCodec.decoder_poly.tidy
  unfold remainingMoves
  fun_prop

theorem queryArgument_poly (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (queryArgument p) (encPair encBits encUnary) encBits := by
  have h0 := (field_poly 0).comp (ComputableTidilyInPolyTime.fst encBits encUnary)
  have hc := (certificate_poly p).comp (ComputableTidilyInPolyTime.fst encBits encUnary)
  have hj : ComputableTidilyInPolyTime (fun z : Word × ℕ => List.replicate z.2 true)
      (encPair encBits encUnary) encBits := by
    simpa only [encUnary_apply] using (ComputableTidilyInPolyTime.snd encBits encUnary).encoded
  unfold queryArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem queryData_poly (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (queryData M p) (encPair encBits encUnary) encBits :=
  (queryCode_poly M p).comp (queryArgument_poly p)

theorem bitData_poly (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (bitData p) (encPair encBits encUnary) encBool := by
  have hc := (certificate_poly p).comp (ComputableTidilyInPolyTime.fst encBits encUnary)
  unfold bitData
  fun_prop

theorem blocksData_poly (ps : List (Polynomial ℕ)) (p R : Polynomial ℕ) :
    ComputableTidilyInPolyTime (blocksData ps p R) (encPair encBits encUnary) (encList encBits) := by
  have h0 := (field_poly 0).comp (ComputableTidilyInPolyTime.fst encBits encUnary)
  have hB : ComputableTidilyInPolyTime
      (fun z : Word × ℕ => (commonBound ps R).eval (field z.1 0).length) (encPair encBits encUnary) encUnary := by
    have hp := ComputableTidilyInPolyTime.unary_eval (commonBound ps R)
    fun_prop
  have hr := ComputableTidilyInPolyTime.replicate (ComputableTidilyInPolyTime.const (ps.length+1)) hB
  have hw := (remainingMoves_poly p).comp (ComputableTidilyInPolyTime.fst encBits encUnary)
  exact projectData_poly.comp (hr.prod (hw.prod (ComputableTidilyInPolyTime.snd encBits encUnary)))

theorem cutsData_poly (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ) :
    ComputableTidilyInPolyTime (cutsData ps M p R) (encPair encBits encUnary) (encList encBits) := by
  have hl := verdictLengths_poly.comp (((widths_poly ps).comp (queryData_poly M p)).prod (bitData_poly p))
  exact cutData_poly.comp (hl.prod (blocksData_poly ps p R))

theorem eachCheck_poly (F : Word → Bool) (hF : ComputableTidilyInPolyTime F encBits encBool)
    (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ) :
    ComputableTidilyInPolyTime (eachCheck F ps M p R) (encPair encBits encUnary) encBool :=
  (checkData_poly F hF ps.length).comp
    ((queryData_poly M p).prod ((bitData_poly p).prod (cutsData_poly ps M p R)))

theorem matrixCPU_poly (F : Word → Bool) (hF : ComputableTidilyInPolyTime F encBits encBool)
    (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ) :
    ComputableTidilyInPolyTime (matrixCPU F ps M p R) encBits encBool := by
  have h0 := field_poly 0
  have hc := certificate_poly p
  have harg : ComputableTidilyInPolyTime (fun s : Word => tup [field s 0,certificate p s]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  have ht : ComputableTidilyInPolyTime (fun s : Word => p.eval (field s 0).length) encBits encUnary := by
    have hp := ComputableTidilyInPolyTime.unary_eval p
    fun_prop
  have hall := ComputableTidilyInPolyTime.allWithInput (ComputableTidilyInPolyTime.range.comp ht)
    (test := fun s j => eachCheck F ps M p R (s,j)) (eachCheck_poly F hF ps M p R)
  exact ((acceptCode_poly M p).comp harg).bool_and' hall

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleAnswerTrace
open QAdvFew.PoQOracle Turing.MultiTapeTM QuantifierProduct
open AdviceTeacherData (field field_poly)
noncomputable section

theorem checkData_spec (V : OTM) (clock : Polynomial ℕ) (F : Word → Bool)
    (hF : ∀ q ys,F (tup (q::ys))=true ↔ sourcePredicate V clock q ys)
    (ms : List ℕ) (answer : Bool) (q : Word) (ys : List Word) :
    checkData F ms.length (q,answer,ys)=true ↔ verdictMatrix ms answer (sourcePredicate V clock q) ys := by
  cases answer with
  | true => simpa only [checkData,verdictMatrix,↓reduceIte] using hF q (ys.take ms.length)
  | false =>
    simp only [checkData,verdictMatrix,Bool.false_eq_true,↓reduceIte,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
    exact not_congr (hF q ys.tail)

theorem eachCheck_spec (V : OTM) (clock : Polynomial ℕ) (F : Word → Bool)
    (hF : ∀ q ys,F (tup (q::ys))=true ↔ sourcePredicate V clock q ys)
    (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ) (s : Word) (j : ℕ) :
    eachCheck F ps M p R (s,j)=true ↔
      verdictMatrix (widths ps (queryData M p (s,j))) (bitData p (s,j))
        (sourcePredicate V clock (queryData M p (s,j))) (cutsData ps M p R (s,j)) := by
  unfold eachCheck
  simpa only [widths,List.length_map] using checkData_spec V clock F hF
    (widths ps (queryData M p (s,j))) (bitData p (s,j)) (queryData M p (s,j)) (cutsData ps M p R (s,j))

theorem certificate_encoded (p : Polynomial ℕ) (x : Word) (ys : List Word) :
    certificate p (tup (x::ys))=(ys.headD []).take (p.eval x.length) := by
  cases ys <;> simp [certificate,field,TupleCodec.decode_tup]

theorem remainingMoves_encoded (p : Polynomial ℕ) (x : Word) (ys : List Word) :
    remainingMoves p (tup (x::ys))=(ys.headD []).drop (p.eval x.length)::ys.tail := by
  cases ys <;> simp [remainingMoves,field,TupleCodec.decode_tup]

theorem queryData_encoded (M : OTM) (p : Polynomial ℕ) (x : Word) (ys : List Word) (j : ℕ) :
    queryData M p (tup (x::ys),j)=queryAt M p x ((ys.headD []).take (p.eval x.length)) j := by
  unfold queryData queryArgument
  rw [certificate_encoded]
  have h0 : field (tup (x::ys)) 0=x := by simp [field,TupleCodec.decode_tup]
  rw [h0,queryCode_encoded]

def projectedCuts (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ)
    (x a : Word) (ys : List Word) (j : ℕ) : List Word :=
  cutData (verdictLengths (queryWidths ps M p x a j) (a.getD j false),
    projectMoves (List.replicate (ps.length+1) ((commonBound ps R).eval x.length)) ys j)

theorem cutsData_encoded (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ)
    (x : Word) (ys : List Word) (j : ℕ) :
    cutsData ps M p R (tup (x::ys),j)=projectedCuts ps M p R x
      ((ys.headD []).take (p.eval x.length)) ((ys.headD []).drop (p.eval x.length)::ys.tail) j := by
  have h0 : field (tup (x::ys)) 0=x := by simp [field,TupleCodec.decode_tup]
  simp only [cutsData,queryData_encoded,bitData,certificate_encoded,blocksData,projectData,h0,
    remainingMoves_encoded,projectedCuts,widths,queryWidths]

theorem matrixCPU_encoded (V : OTM) (clock : Polynomial ℕ) (F : Word → Bool)
    (hF : ∀ q ys,F (tup (q::ys))=true ↔ sourcePredicate V clock q ys)
    (ps : List (Polynomial ℕ)) (M : OTM) (p R : Polynomial ℕ) (x : Word) (ys : List Word) :
    matrixCPU F ps M p R (tup (x::ys))=true ↔ mergedMatrix V clock ps M p R x ys := by
  have h0 : field (tup (x::ys)) 0=x := by simp [field,TupleCodec.decode_tup]
  simp only [matrixCPU,h0,certificate_encoded,acceptCode_encoded,Bool.and_eq_true_iff,List.all_eq_true,
    List.mem_range,mergedMatrix]
  apply and_congr Iff.rfl
  have hpoint (j : ℕ) := eachCheck_spec V clock F hF ps M p R (tup (x::ys)) j
  simp only [queryData_encoded,widths,queryWidths,bitData,certificate_encoded,cutsData_encoded,
    projectedCuts,cutData] at hpoint
  constructor
  · intro h j
    exact (hpoint j.val).mp (h j.val j.isLt)
  · intro h j hj
    exact (hpoint j).mpr (h ⟨j,hj⟩)

end
end StudentTeacher976.Adaptivity.OracleAnswerTrace
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity

private def haltMachine (b : Bool) : OTM where
  k := 0
  g := 0
  δ := fun _ a c => (if b then 1 else 2, a, 1, c, 1)

private theorem haltMachine_result (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).result O x 1 = some b := by
  cases b <;> rfl

private theorem altLen_const (lengths : List ℕ) (start : Bool) (P : Prop) :
    AvgPHETH.AltLen lengths start (fun _ => P) ↔ P := by
  induction lengths generalizing start with
  | nil => rfl
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · intro h; exact h (List.replicate n false) (by simp)
      · exact fun h _ _ => h
    | true =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · rintro ⟨w, hw, h⟩; exact h
      · intro h; exact ⟨List.replicate n false, by simp, h⟩

 theorem empty_mem_sigma (i : ℕ) : (∅ : Language) ∈ Sigma i := by
  refine ⟨haltMachine false, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result false (fun _ => false) s)
  · intro x
    simp only [Set.mem_empty_iff_false]
    have hres : ∀ ys : List Word,
        (haltMachine false).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ False := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true False).symm

 theorem univ_mem_sigma (i : ℕ) : (Set.univ : Language) ∈ Sigma i := by
  refine ⟨haltMachine true, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) s)
  · intro x
    simp only [Set.mem_univ]
    have hres : ∀ ys : List Word,
        (haltMachine true).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ True := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true True).symm

private theorem bitOf_symOf (g : ℕ) (b : Bool) : OTM.bitOf (OTM.symOf g b) = some b := by
  cases b <;> rfl

theorem init_readBits (M : OTM) (x : Word) :
    OTM.readBits (M.init x).work (M.init x).whi = x := by
  classical
  have hmap : (List.range (x.length + 1)).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ))) =
      x.map some ++ [none] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : j < x.length
      · rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
        have hji : (j : ℤ) < x.length := by exact_mod_cast hj
        simp only [OTM.init, Int.natCast_nonneg, hji, and_self, if_true, Int.toNat_natCast]
        rw [List.getD_eq_getElem _ _ hj, bitOf_symOf]
      · have heq : j = x.length := by simp only [List.length_map, List.length_range] at hj1; omega
        subst j
        simp [OTM.init, OTM.bitOf, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.g + 3 by omega)]
  unfold OTM.readBits
  change ((List.map (fun j : ℤ => OTM.bitOf ((M.init x).work j))
      ((List.range ((x.length : ℤ) + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = x
  rw [← List.map_eq_flatMap, List.map_map]
  change (((List.range ((x.length : ℤ) + 1).toNat).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ)))).takeWhile
      (·.isSome)).reduceOption = x
  have hnat : ((x.length : ℤ) + 1).toNat = x.length + 1 := by omega
  rw [hnat, hmap]
  clear hmap hnat
  induction x with
  | nil => rfl
  | cons b x ih => simpa using congrArg (List.cons b) ih

private theorem haltMachine_output (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).output O x 1 = x := by
  change OTM.readBits (Function.update ((haltMachine b).init x).work 0
      (((haltMachine b).init x).work 0)) (max (x.length : ℤ) 0) = x
  rw [Function.update_eq_self, max_eq_left (by omega)]
  exact init_readBits (haltMachine b) x

 theorem inFP_id (i : ℕ) : InFP i (fun x => x) := by
  refine ⟨fun _ => false, haltMachine true, 1, ?_, ?_⟩
  · simpa using empty_mem_sigma i
  · intro x
    constructor
    · simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) x)
    · simpa using haltMachine_output true (fun _ => false) x

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem pure_word_machine (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) (O : Oracle) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by
  obtain ⟨M,hM⟩ := pure_function_native_realization f hf.computableInPolyTime
  obtain ⟨p,hp⟩ := hM O
  exact ⟨M,p,hp⟩

theorem pure_inFP (i : ℕ) (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) : InFP i f := by
  obtain ⟨M,p,hM⟩ := pure_word_machine f hf (fun _ => false)
  refine ⟨fun _ => false,M,p,by simpa using empty_mem_sigma i,?_⟩
  intro x
  exact ⟨by rw [(hM x).1]; rfl,(hM x).2⟩

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem getD_true_iff (o : Option Bool) : o.getD false = true ↔ o = some true := by
   cases o with
   | none => simp
   | some b => cases b <;> simp


 theorem sigma_zero_oracle_pure (O : Oracle) (hO : {x | O x = true} ∈ Sigma 0) :
     ComputableTidilyInPolyTime O encBits encBool :=
   base_oracle_elimination.1 O hO

 theorem inFP_zero_pure {f : Word → Word} (h : InFP 0 f) :
     ComputableTidilyInPolyTime f encBits encBits :=
   base_oracle_elimination.2 f h

 theorem length_function_pure (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (fun x : Word => r x.length) encBits encUnary := by
   have h := ComputableTidilyInPolyTime.length_bits.comp (inFP_zero_pure hr)
   simpa only [Function.comp_def, List.length_replicate] using h

 theorem resource_function_pure (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (fun x : Word => resource r x.length) encBits encUnary := by
   have hpad : ComputableTidilyInPolyTime (fun x : Word => if x.isEmpty then [false] else x) encBits encBits :=
     ComputableTidilyInPolyTime.bitsIsEmpty.cond (ComputableTidilyInPolyTime.const [false]) ComputableTidilyInPolyTime.id'
   have h := (length_function_pure r hr).comp hpad
   convert h using 1
   funext x
   cases x with
   | nil => simp [resource]
   | cons b x => simp [resource, Nat.max_eq_right (show 1 ≤ x.length+1 by omega)]

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem native_boolean_pure (M : OTM) (p : Polynomial ℕ) :
     ComputableTidilyInPolyTime (fun x : Word => (M.result (fun _ => false) x (p.eval x.length)).getD false) encBits encBool :=
   (clocked_oracle_pure_simulation (fun _ => false) (ComputableTidilyInPolyTime.const false) M p).1
end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
open OracleAnswerTrace

/-- Bounded native computation with a fixed Sigma_i oracle has a Sigma_(i+1)
acceptance predicate, via a padded alternating certificate of its actual oracle answers. -/
theorem oracle_clock_language_sigma_succ (i : ℕ) (O : Oracle)
    (hO : {q : Word | O q=true}∈Sigma i) (M : OTM) (p : Polynomial ℕ) :
    {x : Word | M.result O x (p.eval x.length)=some true}∈Sigma (i+1) := by
  obtain ⟨V,clock,ps,hps,hVtotal,hrep⟩ := hO
  have hOracle : ∀ q : Word,O q=true ↔ AvgPHETH.AltLen (ps.map (fun b => b.eval q.length)) true
      (sourcePredicate V clock q) := hrep
  let F := fun s : Word => (V.result (fun _ => false) s (clock.eval s.length)).getD false
  have hF : ComputableTidilyInPolyTime F encBits encBool := native_boolean_pure V clock
  have hFspec : ∀ q ys,F (tup (q::ys))=true ↔ sourcePredicate V clock q ys := by
    intro q ys
    exact getD_true_iff _
  obtain ⟨R,hR⟩ := query_bound M p
  have hcpu := matrixCPU_poly F hF ps M p R
  have hword : ComputableTidilyInPolyTime (fun s : Word => [matrixCPU F ps M p R s]) encBits encBits :=
    hcpu.bitsCons (ComputableTidilyInPolyTime.const [])
  obtain ⟨N,t,hN⟩ := pure_word_machine _ hword (fun _ => false)
  refine ⟨N,t,answerPolynomials ps p R,?_,?_,?_⟩
  · rw [answerPolynomials_length,hps]
  · intro s
    rw [(hN s).1]
    rfl
  · intro x
    change M.result O x (p.eval x.length)=some true ↔
      AvgPHETH.AltLen ((answerPolynomials ps p R).map (fun b => b.eval x.length)) true
        (fun ys => N.result (fun _ => false) (tup (x::ys)) (t.eval (tup (x::ys)).length)=some true)
    have he : (fun ys : List Word =>
        N.result (fun _ => false) (tup (x::ys)) (t.eval (tup (x::ys)).length)=some true)=
          mergedMatrix V clock ps M p R x := by
      funext ys
      apply propext
      rw [(hN (tup (x::ys))).1]
      simp only [List.headD_cons,Option.some.injEq]
      exact matrixCPU_encoded V clock F hFspec ps M p R x ys
    rw [he]
    exact result_iff_normal_form V clock ps O hOracle M p R hR x

theorem delta_subset_sigma_succ (i : ℕ) : Delta i⊆Sigma (i+1) := by
  rintro L ⟨O,M,p,hO,htotal,hL⟩
  have h := oracle_clock_language_sigma_succ i O hO M p
  have he : L={x : Word | M.result O x (p.eval x.length)=some true} := Set.ext hL
  rwa [he]

end StudentTeacher976.Adaptivity
end

section
open StudentTeacher976.Adaptivity QAdvFew.PoQOracle
theorem solution (i : ℕ) (O : Oracle) (hO : {q : Word | O q=true}∈StudentTeacher976.Adaptivity.Sigma i)
    (M : OTM) (p : Polynomial ℕ) :
    {x : Word | M.result O x (p.eval x.length)=some true}∈StudentTeacher976.Adaptivity.Sigma (i+1) :=
  oracle_clock_language_sigma_succ i O hO M p
end
