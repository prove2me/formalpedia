-- Prove2me | solution 1 for ArcKayles192.PSPACE.QBFH.prep_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:51:14.484981+00:00
-- url     : https://prove2.me/submissions/43ef42a1-5c22-4020-9fd0-c38e19d6e8c1

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH
import Mathlib.Computability.TuringMachine.Computable
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_23.hex_c3.Thm_AMRangeAvoid_Characterization_Aux_polyTime_pair
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString

section
namespace ArcKayles192.PSPACE.QBFH.PrepTools
open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem polyTime_of_tidy {f : Bits → Bits} (h : ComputableTidilyInPolyTime f encBits encBits) :
    PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)

theorem polyTime_comp {f g : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => g (f x)) :=
  Turing.TM2ComputableInPolyTime.comp_of_polytime hf.some hg.some

theorem frame_ptime {α : Type} {input : α ↪ List Bool} {b : α → Bits}
    (hb : ComputableTidilyInPolyTime b input encBits) :
    ComputableTidilyInPolyTime (fun a => AMRangeAvoid.Characterization.frame (b a)) input encBits := by
  unfold AMRangeAvoid.Characterization.frame
  exact bitsAppend (bitsAppend ((bitsReplicate true).comp (length_bits.comp hb)) (const [false])) hb

end ArcKayles192.PSPACE.QBFH.PrepTools
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem prep_ucode_zero (B : ℕ) : ucode B 0 = List.replicate B false := by
  simp [ucode]

theorem prep_blk_eq (M : FinTM2) (k : M.K) (s : List (M.Γ k)) (P : ℕ) :
    (List.range P).flatMap (fun i => ucode (width M) (cellIdx M k s[i]?)) =
      (s.take P).flatMap (fun γ => ucode (width M) (symIdx M k γ)) ++
        List.replicate (width M * (P - s.length)) false := by
  induction P generalizing s with
  | zero => simp
  | succ P ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases s with
    | nil =>
      have := ih []
      simp only [List.getElem?_nil, List.take_nil, List.flatMap_nil, List.nil_append,
        List.length_nil, Nat.sub_zero] at this ⊢
      rw [this]
      simp only [cellIdx, prep_ucode_zero, ← List.replicate_add]
      congr 1
      rw [Nat.mul_succ]; omega
    | cons a t =>
      have := ih t
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.take_succ_cons,
        List.flatMap_cons, List.length_cons, Nat.succ_sub_succ] at this ⊢
      rw [this]
      simp [cellIdx]

theorem prep_init_k0 (M : FinTM2) (s : List (M.Γ M.k₀)) : (initList M s).stk M.k₀ = s := by
  simp [initList]

theorem prep_init_ne (M : FinTM2) (s : List (M.Γ M.k₀)) (k : M.K) (h : k ≠ M.k₀) :
    (initList M s).stk k = [] := by
  simp [initList, h]

theorem prep_halt_k1 (M : FinTM2) (s : List (M.Γ M.k₁)) : (haltList M s).stk M.k₁ = s := by
  simp [haltList]

theorem prep_halt_ne (M : FinTM2) (s : List (M.Γ M.k₁)) (k : M.K) (h : k ≠ M.k₁) :
    (haltList M s).stk k = [] := by
  simp [haltList, h]

theorem prep_init_l (M : FinTM2) (s : List (M.Γ M.k₀)) : (initList M s).l = some M.main := rfl
theorem prep_init_var (M : FinTM2) (s : List (M.Γ M.k₀)) : (initList M s).var = M.initialState := rfl
theorem prep_halt_l (M : FinTM2) (s : List (M.Γ M.k₁)) : (haltList M s).l = none := rfl
theorem prep_halt_var (M : FinTM2) (s : List (M.Γ M.k₁)) : (haltList M s).var = M.initialState := rfl

theorem prep_flatMap_const_list {ι : Type} (L : List ι) (blk : ι → Bits → Bits)
    (h : ∀ i, ComputableTidilyInPolyTime (blk i) encBits encBits) :
    ComputableTidilyInPolyTime (fun w => L.flatMap (fun i => blk i w)) encBits encBits := by
  induction L with
  | nil => simpa using (const (encIn := encBits) (encMid := encBits) ([] : Bits))
  | cons a L ih =>
    simp only [List.flatMap_cons]
    exact bitsAppend (h a) ih

theorem prep_P_ptime (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (fun w : Bits => p.eval w.length) encBits encUnary :=
  (unary_eval p).comp length_bits

theorem prep_N_ptime (M : FinTM2) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (fun w : Bits => encLen M (p.eval w.length)) encBits encUnary := by
  have h := unary_mul.comp ((const (encIn := encBits) (width M)).prod
    (unary_add.comp ((const (encIn := encBits) 2).prod
      (unary_mul.comp ((const (encIn := encBits) (Fintype.card M.K)).prod (prep_P_ptime p))))))
  exact h

theorem prep_rep_ptime {n : Bits → ℕ} (hn : ComputableTidilyInPolyTime n encBits encUnary) (b : Bool) :
    ComputableTidilyInPolyTime (fun w => List.replicate (n w) b) encBits encBits :=
  (bitsReplicate b).comp hn

theorem prep_E1_ptime (M : FinTM2) (inv : Bool → M.Γ M.k₀) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (fun w : Bits =>
      encCfg M (p.eval w.length) (initList M (w.map inv))) encBits encBits := by
  classical
  have hP := prep_P_ptime p

  have hblk : ∀ k : M.K, ComputableTidilyInPolyTime (fun w : Bits =>
      (List.range (p.eval w.length)).flatMap (fun i => ucode (width M)
        (cellIdx M k ((initList M (w.map inv)).stk k)[i]?))) encBits encBits := by
    intro k
    by_cases hk : k = M.k₀
    · subst hk
      simp only [prep_init_k0, prep_blk_eq, List.length_map, ← List.map_take, List.flatMap_map]
      rw [show (fun b => ucode (width M) (symIdx M M.k₀ (inv b))) = (fun b : Bool =>
          if b then ucode (width M) (symIdx M M.k₀ (inv true))
          else ucode (width M) (symIdx M M.k₀ (inv false))) from funext (fun b => by cases b <;> rfl)]
      refine bitsAppend ?_ ?_
      · refine flatMapToBitsWithInput (enc := encBool)
          (bitsToList.comp (bitsTakeWithInput id' hP)) ?_
        exact ite' (snd _ _) (const _) (const _)
      · exact prep_rep_ptime (unary_mul.comp ((const (width M)).prod
          (unary_sub.comp (hP.prod length_bits)))) false
    · simp only [prep_init_ne M _ k hk, prep_blk_eq, List.take_nil, List.flatMap_nil,
        List.nil_append, List.length_nil, Nat.sub_zero]
      exact prep_rep_ptime (unary_mul.comp ((const (width M)).prod hP)) false
  unfold encCfg
  simp only [prep_init_l, prep_init_var]
  refine bitsAppend (bitsAppend (const _) (const _)) ?_
  exact prep_flatMap_const_list (kList M) _ hblk

theorem prep_E2_ptime (M : FinTM2) (o : M.Γ M.k₁) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (fun w : Bits =>
      encCfg M (p.eval w.length) (haltList M [o])) encBits encBits := by
  classical
  have hP := prep_P_ptime p
  have hblk : ∀ k : M.K, ComputableTidilyInPolyTime (fun w : Bits =>
      (List.range (p.eval w.length)).flatMap (fun i => ucode (width M)
        (cellIdx M k ((haltList M [o]).stk k)[i]?))) encBits encBits := by
    intro k
    by_cases hk : k = M.k₁
    · subst hk
      simp only [prep_halt_k1, prep_blk_eq, List.length_singleton]
      have ht : ∀ P : ℕ, ([o].take P).flatMap (fun γ => ucode (width M) (symIdx M M.k₁ γ)) =
          if decide (0 < P) then ucode (width M) (symIdx M M.k₁ o) else [] := by
        intro P; cases P <;> simp
      simp only [ht]
      refine bitsAppend (ite' (unary_lt' (const 0) hP) (const _) (const _)) ?_
      exact prep_rep_ptime (unary_mul.comp ((const (width M)).prod
          (unary_sub.comp (hP.prod (const 1))))) false
    · simp only [prep_halt_ne M _ k hk, prep_blk_eq, List.take_nil, List.flatMap_nil,
        List.nil_append, List.length_nil, Nat.sub_zero]
      exact prep_rep_ptime (unary_mul.comp ((const (width M)).prod hP)) false
  unfold encCfg
  simp only [prep_halt_l, prep_halt_var]
  refine bitsAppend (bitsAppend (const _) (const _)) ?_
  exact prep_flatMap_const_list (kList M) _ hblk

theorem prep_tuple3 (a b c : Bits) : tupleCode [a, b, c] = AMRangeAvoid.Characterization.frame a ++
    (AMRangeAvoid.Characterization.frame b ++ AMRangeAvoid.Characterization.frame c) := by
  simp [tupleCode]

theorem prep_Q_ptime (M : FinTM2) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (fun w : Bits => tupleCode [List.replicate (p.eval w.length) true,
      List.replicate (encLen M (p.eval w.length)) true,
      List.replicate (encLen M (p.eval w.length)) true]) encBits encBits := by
  simp only [prep_tuple3]
  have hN := prep_rep_ptime (prep_N_ptime M p) true
  exact bitsAppend (PrepTools.frame_ptime (prep_rep_ptime (prep_P_ptime p) true))
    (bitsAppend (PrepTools.frame_ptime hN) (PrepTools.frame_ptime hN))

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing AMRangeAvoid.Characterization

theorem prep_polytime (M : FinTM2) (inv : Bool → M.Γ M.k₀) (o : M.Γ M.k₁) (p : Polynomial ℕ)
    (F : Bits → Bits) (hF : PolyTime F) :
    ∃ prep : Bits → Bits, PolyTime prep ∧ ∀ w : Bits,
      prep w = tupleCode [List.replicate (encLen M (p.eval w.length)) true,
        tupleCode [List.replicate (encLen M (p.eval w.length)) true,
          tupleCode [F (tupleCode [List.replicate (p.eval w.length) true,
              List.replicate (encLen M (p.eval w.length)) true,
              List.replicate (encLen M (p.eval w.length)) true]),
            tupleCode [encCfg M (p.eval w.length) (initList M (w.map inv)),
              encCfg M (p.eval w.length) (haltList M [o])]]]] := by
  have hA := PrepTools.polyTime_of_tidy (prep_rep_ptime (prep_N_ptime M p) true)
  have hFQ := PrepTools.polyTime_comp (PrepTools.polyTime_of_tidy (prep_Q_ptime M p)) hF
  have hB := AMRangeAvoid.Characterization.Aux.polyTime_pair
    (PrepTools.polyTime_of_tidy (prep_E1_ptime M inv p))
    (PrepTools.polyTime_of_tidy (prep_E2_ptime M o p))
  exact ⟨_, AMRangeAvoid.Characterization.Aux.polyTime_pair hA
    (AMRangeAvoid.Characterization.Aux.polyTime_pair hA
      (AMRangeAvoid.Characterization.Aux.polyTime_pair hFQ hB)), fun w => rfl⟩

end ArcKayles192.PSPACE.QBFH
end


open ArcKayles192.PSPACE.QBFH Turing AMRangeAvoid.Characterization

theorem solution (M : FinTM2) (inv : Bool → M.Γ M.k₀) (o : M.Γ M.k₁) (p : Polynomial ℕ)
    (F : Bits → Bits) (hF : PolyTime F) :
    ∃ prep : Bits → Bits, PolyTime prep ∧ ∀ w : Bits,
      prep w = tupleCode [List.replicate (encLen M (p.eval w.length)) true,
        tupleCode [List.replicate (encLen M (p.eval w.length)) true,
          tupleCode [F (tupleCode [List.replicate (p.eval w.length) true,
              List.replicate (encLen M (p.eval w.length)) true,
              List.replicate (encLen M (p.eval w.length)) true]),
            tupleCode [encCfg M (p.eval w.length) (initList M (w.map inv)),
              encCfg M (p.eval w.length) (haltList M [o])]]]] :=
  ArcKayles192.PSPACE.QBFH.prep_polytime M inv o p F hF
