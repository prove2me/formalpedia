-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Aux.rhs_of_reduces_sslb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:15:34.660725+00:00
-- url     : https://prove2.me/submissions/9e22421f-5172-41aa-9aa5-fd4817e42397

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Mathlib.Computability.TuringMachine.Computable
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_23.hex_c3.Thm_AMRangeAvoid_Characterization_Aux_polyTime_pair
import Theorems.hex_a3.hex_72.Thm_AMRangeAvoid_Characterization_Aux_polyTime_outlen

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem polyTime_of_tidy {f : Bits → Bits} (h : ComputableTidilyInPolyTime f encBits encBits) :
    PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)

theorem polyTime_comp {f g : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => g (f x)) :=
  Turing.TM2ComputableInPolyTime.comp_of_polytime hf.some hg.some

theorem polyTime_tee {f : Bits → Bits} (hf : PolyTime f) : PolyTime (fun x => x ++ f x) := by
  obtain ⟨h⟩ := Turing.TM2ComputableInPolyTime.tee hf.some
  exact ⟨{ h with outputsFun := fun a => h.outputsFun a }⟩

def TOOLS_readUnaryImpl (b : Bits) : Option (ℕ × Bits) :=
  if decide (b.idxOf false < b.length) then some (b.idxOf false, b.drop (b.idxOf false + 1)) else none

theorem TOOLS_readUnary_eq (b : Bits) : readUnary b = TOOLS_readUnaryImpl b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a
    · simp [readUnary, TOOLS_readUnaryImpl]
    · simp only [readUnary, ih, TOOLS_readUnaryImpl]
      by_cases h : b.idxOf false < b.length
      · simp [h]
      · simp [h]

theorem readUnary_ptime :
    ComputableTidilyInPolyTime readUnary encBits (encOption (encPair encUnary encBits)) := by
  have : readUnary = TOOLS_readUnaryImpl := funext TOOLS_readUnary_eq
  rw [this]
  unfold TOOLS_readUnaryImpl
  have hl : ComputableTidilyInPolyTime (fun b : Bits => b) encBits (encList encBool) := bitsToList
  have hi : ComputableTidilyInPolyTime (fun b : Bits => b.idxOf false) encBits encUnary :=
    idxOfWithInput hl (const false)
  refine ite' (unary_lt' hi length_bits) ?_ (const none)
  refine (optionSome _).comp (hi.prod ?_)
  refine bitsDropWithInput id' ?_
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hi

theorem frame_ptime : ComputableTidilyInPolyTime frame encBits encBits := by
  unfold frame
  refine bitsAppend (bitsAppend ((bitsReplicate true).comp length_bits) (const [false])) id'

def TOOLS_readFrameImpl (b : Bits) : Option (Bits × Bits) :=
  (readUnary b).elim none (fun p => if decide (p.1 ≤ p.2.length) then some (p.2.take p.1, p.2.drop p.1) else none)

theorem TOOLS_readFrame_eq (b : Bits) : readFrame b = TOOLS_readFrameImpl b := by
  unfold readFrame TOOLS_readFrameImpl
  rcases readUnary b with _ | ⟨n, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : n ≤ rest.length <;> simp [h]

theorem readFrame_ptime :
    ComputableTidilyInPolyTime readFrame encBits (encOption (encPair encBits encBits)) := by
  have : readFrame = TOOLS_readFrameImpl := funext TOOLS_readFrame_eq
  rw [this]
  unfold TOOLS_readFrameImpl
  refine optionElimWithInput readUnary_ptime (const none) ?_
  have hn : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.1)
      (encPair encBits (encPair encUnary encBits)) encUnary := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := (snd _ _).snd'
  refine ite' (unary_le' hn (length_bits.comp hr)) ?_ (const none)
  exact (optionSome _).comp ((bitsTakeWithInput hr hn).prod (bitsDropWithInput hr hn))

def TOOLS_readFramesStep (k : ℕ) (p : Bits × (Bits × Bits)) : Option (List Bits × Bits) :=
  (readFrames k p.2.2).elim none (fun q => some (p.2.1 :: q.1, q.2))

theorem TOOLS_readFrames_succ_eq (k : ℕ) (b : Bits) :
    readFrames (k + 1) b = (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) := by
  simp only [readFrames, TOOLS_readFramesStep]
  rcases readFrame b with _ | ⟨a, rest⟩
  · rfl
  · simp only [Option.elim_some]
    cases h : readFrames k rest <;> simp [h]

theorem readFrames_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (readFrames k) encBits
      (encOption (encPair (encList encBits) encBits)) := by
  induction k with
  | zero =>
    have : readFrames 0 = fun b => some ([], b) := funext fun _ => rfl
    rw [this]
    exact (optionSome _).comp ((const []).prod id')
  | succ k ih =>
    have : readFrames (k + 1) = fun b => (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) :=
      funext (TOOLS_readFrames_succ_eq k)
    rw [this]
    refine optionElimWithInput readFrame_ptime (const none) ?_
    unfold TOOLS_readFramesStep
    have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
        (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
    refine optionElimWithInput (ih.comp hr) (const none) ?_
    have ha : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.1.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (fst _ _).snd'.fst'
    have has : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        (encList encBits) := (snd _ _).fst'
    have ht : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.2)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (snd _ _).snd'
    exact (optionSome _).comp ((cons' ha has).prod ht)

theorem tupleCode_ptime : ComputableTidilyInPolyTime tupleCode (encList encBits) encBits := by
  unfold tupleCode
  exact bitsFlatten (map frame_ptime)

theorem natCode_ptime : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  exact frame_ptime.comp natBits

theorem TOOLS_bitsNat_eq_ofBits (b : Bits) : bitsNat b = ofBits b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    simp only [bitsNat, ofBits, List.foldr_cons] at *
    rw [ih]; cases a <;> simp [Nat.bit] <;> omega

theorem bitsNat_ptime : ComputableTidilyInPolyTime bitsNat encBits encNat := by
  have : bitsNat = ofBits := funext TOOLS_bitsNat_eq_ofBits
  rw [this]; exact bitsToNat

def TOOLS_readNatImpl (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if decide ((bitsNat p.1).bits = p.1) then some (bitsNat p.1, p.2) else none)

theorem TOOLS_readNat_eq (b : Bits) : readNat b = TOOLS_readNatImpl b := by
  unfold readNat TOOLS_readNatImpl
  rcases readFrame b with _ | ⟨pl, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : (bitsNat pl).bits = pl <;> simp [h]

theorem readNat_ptime :
    ComputableTidilyInPolyTime readNat encBits (encOption (encPair encNat encBits)) := by
  have : readNat = TOOLS_readNatImpl := funext TOOLS_readNat_eq
  rw [this]
  unfold TOOLS_readNatImpl
  refine optionElimWithInput readFrame_ptime (const none) ?_
  have hp : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
  have hn := bitsNat_ptime.comp hp
  refine ite' (decide_eq' (natBits.comp hn) hp) ?_ (const none)
  exact (optionSome _).comp (hn.prod hr)

end AMRangeAvoid.Characterization.Clib

namespace AMRangeAvoid.Characterization.Aux.TR

open AMRangeAvoid.Characterization

theorem readUnary_rep (n : ℕ) (r : Bits) :
    readUnary (List.replicate n true ++ false :: r) = some (n, r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readUnary, ih]

theorem readFrame_frame (a r : Bits) : readFrame (frame a ++ r) = some (a, r) := by
  have : frame a ++ r = List.replicate a.length true ++ false :: (a ++ r) := by
    simp [frame]
  rw [this]
  simp [readFrame, readUnary_rep]

theorem readFrames_tuple (l : List Bits) (r : Bits) :
    readFrames l.length ((l.map frame).flatten ++ r) = some (l, r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc]
    simp [readFrames, readFrame_frame, ih]

theorem readFrames_tupleCode (l : List Bits) :
    readFrames l.length (tupleCode l) = some (l, []) := by
  have := readFrames_tuple l []
  simpa [tupleCode] using this

theorem readFrames_length : ∀ (k : ℕ) (b : Bits) (l : List Bits) (r : Bits),
    readFrames k b = some (l, r) → l.length = k
  | 0, b, l, r, h => by simp [readFrames] at h; rw [h.1]; rfl
  | k + 1, b, l, r, h => by
    simp only [readFrames] at h
    rcases h1 : readFrame b with _ | ⟨a, rest⟩
    · simp [h1] at h
    · rw [h1] at h
      rcases h2 : readFrames k rest with _ | ⟨as, tail⟩
      · simp [h2] at h
      · simp [h2] at h
        rw [← h.1]
        simp [readFrames_length k rest as tail h2]

theorem readFrames_three {b : Bits} {l : List Bits} {r : Bits} (h : readFrames 3 b = some (l, r)) :
    ∃ x y z, l = [x, y, z] := by
  have := readFrames_length 3 b l r h
  match l, this with
  | [x, y, z], _ => exact ⟨x, y, z, rfl⟩

theorem readFrames_two {b : Bits} {l : List Bits} {r : Bits} (h : readFrames 2 b = some (l, r)) :
    ∃ x y, l = [x, y] := by
  have := readFrames_length 2 b l r h
  match l, this with
  | [x, y], _ => exact ⟨x, y, rfl⟩

theorem readFrames_three_tc (x y z : Bits) : readFrames 3 (tupleCode [x, y, z]) = some ([x, y, z], []) :=
  readFrames_tupleCode [x, y, z]

theorem readFrames_two_tc (x y : Bits) : readFrames 2 (tupleCode [x, y]) = some ([x, y], []) :=
  readFrames_tupleCode [x, y]

theorem program_tc (V : AMVerifier) (x r w : Bits) :
    V.program (tupleCode [x, r, w]) = [V.run x r w] := by
  simp [AMVerifier.program, readFrames_three_tc]

theorem program_nil (V : AMVerifier) : V.program [] = [false] := by
  simp [AMVerifier.program, readFrames, readFrame, readUnary]

theorem take_wordBits {P P' : ℕ} (h : P ≤ P') (w : Word P') :
    (wordBits w).take P = wordBits (fun i : Fin P => w (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [wordBits, h]
  · intro i h1 h2
    simp [wordBits]

theorem wordBits_length {n : ℕ} (w : Word n) : (wordBits w).length = n := by
  simp [wordBits]

def extW {P P' : ℕ} (w : Word P) : Word P' := fun i => if h : i.1 < P then w ⟨i.1, h⟩ else false

theorem take_wordBits_extW {P P' : ℕ} (h : P ≤ P') (w : Word P) :
    (wordBits (extW (P' := P') w)).take P = wordBits w := by
  rw [take_wordBits h]
  congr 1
  funext i
  simp [extW, Fin.castLE]

noncomputable def Pb : Polynomial ℕ := Polynomial.C 4000000 * (Polynomial.X + 1) ^ 12

theorem Pb_eval (L : ℕ) : Pb.eval L = protocolBound L := by
  simp [Pb, protocolBound]

theorem protocolBound_mono {a b : ℕ} (h : a ≤ b) : protocolBound a ≤ protocolBound b := by
  unfold protocolBound
  have : (a + 1) ^ 12 ≤ (b + 1) ^ 12 := Nat.pow_le_pow_left (by omega) 12
  omega

noncomputable def Vlen (q : Polynomial ℕ) : LengthPolynomial where
  polynomial := (Pb.comp q).map (Nat.castRingHom ℚ)
  value := fun L => protocolBound (q.eval L)
  spec := by
    intro n
    rw [Polynomial.eval_natCast_map, Polynomial.eval_comp, Pb_eval]
    simp

noncomputable def Vc (f : Bits → Bits) (q : Polynomial ℕ) : AMVerifier where
  random := Vlen q
  response := Vlen q
  run x r w := protocolAccept (f x) (r.take (protocolBound (f x).length))
    (w.take (protocolBound (f x).length))

def pad (n : ℕ) (r : Bits) : Bits := r ++ List.replicate (n - r.length) false

theorem pad_length {n : ℕ} {r : Bits} (h : r.length ≤ n) : (pad n r).length = n := by
  simp [pad]; omega

theorem take_pad {n : ℕ} {r : Bits} : (pad n r).take r.length = r := by
  simp [pad]

end AMRangeAvoid.Characterization.Aux.TR

namespace AMRangeAvoid.Characterization.Aux.TR

open AMRangeAvoid.Characterization

attribute [local irreducible] protocolBound

theorem Vc_random (f : Bits → Bits) (q : Polynomial ℕ) (L : ℕ) :
    (Vc f q).random.value L = protocolBound (q.eval L) := rfl

theorem Vc_response (f : Bits → Bits) (q : Polynomial ℕ) (L : ℕ) :
    (Vc f q).response.value L = protocolBound (q.eval L) := rfl

theorem Vc_run (f : Bits → Bits) (q : Polynomial ℕ) (x r w : Bits) :
    (Vc f q).run x r w = protocolAccept (f x) (r.take (protocolBound (f x).length))
      (w.take (protocolBound (f x).length)) := rfl

theorem sslb_run (x r w : Bits) : sslbVerifier.run x r w = protocolAccept x r w := rfl

theorem Vc_complete (f : Bits → Bits) (q : Polynomial ℕ)
    (hq : ∀ b, (f b).length ≤ q.eval b.length) (problem : PromiseProblem)
    (hyes : ∀ x ∈ problem.yes, f x ∈ SSLB.yes)
    (hc : ∀ x ∈ SSLB.yes, ∀ r : Word (sslbVerifier.random.value x.length),
      ∃ w : Word (sslbVerifier.response.value x.length),
        sslbVerifier.run x (wordBits r) (wordBits w) = true) :
    ∀ x ∈ problem.yes, ∀ r : Word ((Vc f q).random.value x.length),
      ∃ w : Word ((Vc f q).response.value x.length),
        (Vc f q).run x (wordBits r) (wordBits w) = true := by
  intro x hx r
  have hP : protocolBound (f x).length ≤ (Vc f q).random.value x.length :=
    protocolBound_mono (hq x)
  have hP2 : protocolBound (f x).length ≤ (Vc f q).response.value x.length :=
    protocolBound_mono (hq x)
  obtain ⟨w0, hw0⟩ := hc (f x) (hyes x hx) (fun i => r (Fin.castLE hP i))
  refine ⟨extW w0, ?_⟩
  have e := take_wordBits_extW hP2 w0
  rw [Vc_run, take_wordBits hP]
  erw [e]
  rw [sslb_run] at hw0
  exact hw0

theorem fiber_card (P P' : ℕ) (h : P ≤ P') (s : Word P) :
    (Finset.univ.filter (fun r : Word P' => (fun i : Fin P => r (Fin.castLE h i)) = s)).card
      ≤ 2 ^ (P' - P) := by
  have hc : (Finset.univ : Finset (Fin (P' - P) → Bool)).card = 2 ^ (P' - P) := by
    simp
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun r j => r ⟨P + j.1, by omega⟩) ?_ ?_
  · intro r _; simp
  · intro r1 hr1 r2 hr2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hr1 hr2
    have hr1' : (fun i : Fin P => r1 (Fin.castLE h i)) = s := hr1
    have hr2' : (fun i : Fin P => r2 (Fin.castLE h i)) = s := hr2
    funext i
    by_cases hi : i.1 < P
    · have e1 := congrFun hr1' ⟨i.1, hi⟩
      have e2 := congrFun hr2' ⟨i.1, hi⟩
      simp only [Fin.castLE] at e1 e2
      rw [show i = ⟨i.1, by omega⟩ from rfl, e1, e2]
    · have e := congrFun heq ⟨i.1 - P, by omega⟩
      simp only at e
      have : (⟨P + (i.1 - P), by omega⟩ : Fin P') = i := by ext; simp; omega
      rw [this] at e
      exact e

theorem count_le {P P' : ℕ} (h : P ≤ P') (A : Word P → Prop) [DecidablePred A]
    (B : Word P' → Prop) [DecidablePred B]
    (hAB : ∀ r, B r → A (fun i : Fin P => r (Fin.castLE h i))) :
    (Finset.univ.filter B).card ≤ (Finset.univ.filter A).card * 2 ^ (P' - P) := by
  have hsub : Finset.univ.filter B ⊆ (Finset.univ.filter A).biUnion (fun s => Finset.univ.filter
        (fun r : Word P' => (fun i : Fin P => r (Fin.castLE h i)) = s)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, hAB r hr, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ s ∈ Finset.univ.filter A, (Finset.univ.filter
        (fun r : Word P' => (fun i : Fin P => r (Fin.castLE h i)) = s)).card
      ≤ ∑ s ∈ Finset.univ.filter A, 2 ^ (P' - P) := Finset.sum_le_sum (fun s _ => fiber_card P P' h s)
    _ = (Finset.univ.filter A).card * 2 ^ (P' - P) := by simp

theorem Vc_sound (f : Bits → Bits) (q : Polynomial ℕ)
    (hq : ∀ b, (f b).length ≤ q.eval b.length) (problem : PromiseProblem)
    (hno : ∀ x ∈ problem.no, f x ∈ SSLB.no)
    (hs : ∀ x ∈ SSLB.no,
      3 * sslbVerifier.answerableCount x ≤ 2 ^ (sslbVerifier.random.value x.length)) :
    ∀ x ∈ problem.no, 3 * (Vc f q).answerableCount x ≤ 2 ^ ((Vc f q).random.value x.length) := by
  intro x hx
  have hP : protocolBound (f x).length ≤ (Vc f q).random.value x.length :=
    protocolBound_mono (hq x)
  have hP2 : protocolBound (f x).length ≤ (Vc f q).response.value x.length :=
    protocolBound_mono (hq x)
  have h3 := hs (f x) (hno x hx)
  unfold AMVerifier.answerableCount at h3 ⊢
  have hle := count_le hP (fun r : Word (sslbVerifier.random.value (f x).length) =>
      ∃ w : Word (sslbVerifier.response.value (f x).length),
        sslbVerifier.run (f x) (wordBits r) (wordBits w) = true)
    (fun r : Word ((Vc f q).random.value x.length) =>
      ∃ w : Word ((Vc f q).response.value x.length),
        (Vc f q).run x (wordBits r) (wordBits w) = true) (by
      rintro r ⟨w, hw⟩
      refine ⟨fun i => w (Fin.castLE hP2 i), ?_⟩
      rw [Vc_run, take_wordBits hP, take_wordBits hP2] at hw
      rw [sslb_run]
      exact hw)
  have e1 : sslbVerifier.random.value (f x).length = protocolBound (f x).length := rfl
  refine (Nat.mul_le_mul_left 3 hle).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ h3).trans ?_
  rw [← pow_add]
  apply le_of_eq
  congr 1
  rw [e1]
  omega

end AMRangeAvoid.Characterization.Aux.TR

namespace AMRangeAvoid.Characterization.Aux.TR

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

@[fun_prop] theorem TR_readFrames' {γ : Type} {enc : γ ↪ List Bool} {g : γ → Bits} (k : ℕ)
    (hg : ComputableTidilyInPolyTime g enc encBits) :
    ComputableTidilyInPolyTime (fun x => readFrames k (g x)) enc
      (encOption (encPair (encList encBits) encBits)) :=
  (readFrames_ptime k).comp hg

@[fun_prop] theorem TR_tupleCode' {γ : Type} {enc : γ ↪ List Bool} {g : γ → List Bits}
    (hg : ComputableTidilyInPolyTime g enc (encList encBits)) :
    ComputableTidilyInPolyTime (fun x => tupleCode (g x)) enc encBits :=
  tupleCode_ptime.comp hg

@[fun_prop] theorem TR_eval' {γ : Type} {enc : γ ↪ List Bool} {g : γ → ℕ} (p : Polynomial ℕ)
    (hg : ComputableTidilyInPolyTime g enc encUnary) :
    ComputableTidilyInPolyTime (fun x => p.eval (g x)) enc encUnary :=
  (unary_eval p).comp hg

def ex (k : ℕ) (b : Bits) : Bits := (readFrames k b).elim [] (fun t => t.1.headD [])

theorem ex_ptime (k : ℕ) : ComputableTidilyInPolyTime (ex k) encBits encBits := by
  unfold ex
  fun_prop

noncomputable def post (c : Bits) : Bits :=
  (readFrames 2 c).elim [] (fun p => (readFrames 3 (p.1.headD [])).elim []
    (fun t => if t.2.isEmpty then
      tupleCode [p.1.tail.headD [], (t.1.tail.headD []).take (Pb.eval (p.1.tail.headD []).length),
        (t.1.tail.tail.headD []).take (Pb.eval (p.1.tail.headD []).length)] else []))

theorem post_ptime : ComputableTidilyInPolyTime post encBits encBits := by
  unfold post
  fun_prop

def mid (c : Bits) : Bits :=
  (readFrames 2 c).elim [] (fun p => tupleCode [p.1.tail.headD [],
    (readFrames 2 (p.1.headD [])).elim [] (fun t => t.1.tail.headD [])])

theorem mid_ptime : ComputableTidilyInPolyTime mid encBits encBits := by
  unfold mid
  fun_prop

def fin (Q : Polynomial ℕ) (d : Bits) : Bits :=
  (readFrames 2 d).elim [] (fun p => (readFrames 2 (p.1.headD [])).elim []
    (fun p2 => (readFrames 2 (p2.1.headD [])).elim []
      (fun t => if t.2.isEmpty then
        (p.1.tail.headD []) ++ List.replicate (Q.eval (t.1.headD []).length - (p.1.tail.headD []).length) false
        else [])))

theorem fin_ptime (Q : Polynomial ℕ) : ComputableTidilyInPolyTime (fin Q) encBits encBits := by
  unfold fin
  fun_prop

end AMRangeAvoid.Characterization.Aux.TR

namespace AMRangeAvoid.Characterization.Aux.TR

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM

attribute [local irreducible] protocolBound

theorem prog_eq (f : Bits → Bits) (q : Polynomial ℕ) (b : Bits) :
    (Vc f q).program b = sslbVerifier.program (post (tupleCode [b, f (ex 3 b)])) := by
  simp only [post, readFrames_two_tc, Option.elim, List.headD, List.tail]
  rcases h : readFrames 3 b with _ | ⟨l, rest⟩
  · rw [program_nil]; simp [AMVerifier.program, h]
  · obtain ⟨x, y, z, rfl⟩ := readFrames_three h
    have hex : ex 3 b = x := by simp [ex, h]
    rw [hex]
    cases rest with
    | nil =>
      simp only [List.isEmpty_nil, if_true, Pb_eval]
      rw [program_tc]
      simp only [AMVerifier.program, h]
      rfl
    | cons a rest =>
      simp only [List.isEmpty_cons]
      rw [if_neg (by simp), program_nil]
      simp [AMVerifier.program, h]

def GS (gS : Bits → Bits → Bits) (b : Bits) : Bits := match readFrames 2 b with
  | some ([x, y], []) => gS x y
  | _ => []

theorem GS_tc (gS : Bits → Bits → Bits) (x y : Bits) : GS gS (tupleCode [x, y]) = gS x y := by
  simp [GS, readFrames_two_tc]

theorem G_eq (f : Bits → Bits) (q : Polynomial ℕ) (gS : Bits → Bits → Bits) (b : Bits) :
    (match readFrames 2 b with
      | some ([x, y], []) => pad ((Vc f q).random.value x.length) (gS (f x) y)
      | _ => []) =
    fin (Pb.comp q) (tupleCode [tupleCode [b, f (ex 2 b)],
      GS gS (mid (tupleCode [b, f (ex 2 b)]))]) := by
  rcases h : readFrames 2 b with _ | ⟨l, rest⟩
  · simp [fin, readFrames_two_tc, h]
  · obtain ⟨x, y, rfl⟩ := readFrames_two h
    have hex : ex 2 b = x := by simp [ex, h]
    rw [hex]
    have hmid : mid (tupleCode [b, f x]) = tupleCode [f x, y] := by
      simp [mid, readFrames_two_tc, h]
    rw [hmid, GS_tc]
    cases rest with
    | nil =>
      simp only [fin, readFrames_two_tc, Option.elim, List.headD, List.tail, h,
        List.isEmpty_nil, if_true, pad, Polynomial.eval_comp, Pb_eval]
      rfl
    | cons a rest =>
      simp [fin, readFrames_two_tc, h]

end AMRangeAvoid.Characterization.Aux.TR

namespace AMRangeAvoid.Characterization.Aux

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open AMRangeAvoid.Characterization.Aux.TR

attribute [local irreducible] protocolBound

theorem TR_main (problem : PromiseProblem)
    (hred : PromiseReduces problem SSLB)
    (hV : WitnessesAM SSLB sslbVerifier)
    (hS : SearchReducesToAvoid (TargetedHitting SSLB sslbVerifier)) :
    ∃ V : AMVerifier, WitnessesAM problem V ∧
      SearchReducesToAvoid (TargetedHitting problem V) := by
  obtain ⟨f, hf, hyes, hno⟩ := hred
  obtain ⟨q, hq⟩ := polyTime_outlen hf
  obtain ⟨fS, gS, hfS, hgS, hspec⟩ := hS
  have hid : PolyTime (fun b : Bits => b) :=
    polyTime_of_tidy Turing.MultiTapeTM.ComputableTidilyInPolyTime.id'
  refine ⟨Vc f q, ⟨?_, Vc_complete f q hq problem hyes hV.2.1,
    Vc_sound f q hq problem hno hV.2.2⟩, ?_⟩
  · -- efficiency
    have h1 : PolyTime (fun b => tupleCode [b, f (ex 3 b)]) :=
      polyTime_pair hid (polyTime_comp (polyTime_of_tidy (ex_ptime 3)) hf)
    have h2 := polyTime_comp (polyTime_comp h1 (polyTime_of_tidy post_ptime)) hV.1
    show PolyTime (Vc f q).program
    have e : (Vc f q).program = fun b => sslbVerifier.program (post (tupleCode [b, f (ex 3 b)])) :=
      funext (prog_eq f q)
    rw [e]
    exact h2
  · refine ⟨fun x => fS (f x), fun x y => pad ((Vc f q).random.value x.length) (gS (f x) y),
      polyTime_comp hf hfS, ?_, ?_⟩
    · have h1 : PolyTime (fun b => tupleCode [b, f (ex 2 b)]) :=
        polyTime_pair hid (polyTime_comp (polyTime_of_tidy (ex_ptime 2)) hf)
      have hG : PolyTime (GS gS) := hgS
      have h2 : PolyTime (fun c => tupleCode [c, GS gS (mid c)]) :=
        polyTime_pair hid (polyTime_comp (polyTime_of_tidy mid_ptime) hG)
      have h3 := polyTime_comp (polyTime_comp h1 h2) (polyTime_of_tidy (fin_ptime (Pb.comp q)))
      refine (congrArg PolyTime (funext fun b => ?_)).mpr h3
      exact G_eq f q gS b
    · intro x
      obtain ⟨C, hdec, hout, hlen, hcor⟩ := hspec (f x)
      have hP : protocolBound (f x).length ≤ (Vc f q).random.value x.length :=
        protocolBound_mono (hq x)
      have hP2 : protocolBound (f x).length ≤ (Vc f q).response.value x.length :=
        protocolBound_mono (hq x)
      refine ⟨C, hdec, hout, ?_, ?_⟩
      · intro y hy
        have := hlen y hy
        exact pad_length (by rw [this]; exact hP)
      · intro y hx hy hni
        obtain ⟨hl, hrej⟩ := hcor y (hno x hx) hy hni
        refine ⟨pad_length (by rw [hl]; exact hP), ?_⟩
        intro w
        rw [Vc_run, take_wordBits hP2]
        have hl' : protocolBound (f x).length = (gS (f x) y).length := hl.symm
        conv => lhs; arg 2; rw [hl']
        rw [take_pad]
        exact hrej _

end AMRangeAvoid.Characterization.Aux

open AMRangeAvoid.Characterization

theorem solution (problem : PromiseProblem)
    (hred : PromiseReduces problem SSLB)
    (hV : WitnessesAM SSLB sslbVerifier)
    (hS : SearchReducesToAvoid (TargetedHitting SSLB sslbVerifier)) :
    ∃ V : AMVerifier, WitnessesAM problem V ∧
      SearchReducesToAvoid (TargetedHitting problem V) :=
  AMRangeAvoid.Characterization.Aux.TR_main problem hred hV hS
