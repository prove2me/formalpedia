-- Prove2me | solution 1 for BinaryTM2.self_delimiting_arithmetic_codecs
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:58:20.584265+00:00
-- url     : https://prove2.me/submissions/3a1a3161-ee61-4791-934d-3595273a8e9b

import Mathlib
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Definitions.hex_ef.hex_ba.Def_OAILP_QF_BitStackRationalDivision
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding

open Function ExponomialAssortment.FPTAS
open OAI.ExactQuantumFactoring.BitStackProgram

namespace PackingCodecs
noncomputable section

private abbrev Word := List Bool
private def field (x : Word) := List.replicate x.length true ++ false::x
private abbrev packed (A : Type) (e : A → Word) := prodCode e (id : Word→Word)
private def plain (A : Type) (e : A → Word) := fun p : A×Word => e p.1 ++ p.2
private inductive R | io | width | reversed | flag | word deriving DecidableEq
private instance : Fintype R := Fintype.ofList [.io,.width,.reversed,.flag,.word] (by intro j; cases j <;> simp)
open R
private def cells (x w r f b : Word) : Store R
  | .io => x | .width => w | .reversed => r | .flag => f | .word => b
private lemma iU (x w r f b z : Word) : update (cells x w r f b) io z=cells z w r f b := by funext j; cases j <;> rfl
private lemma wU (x w r f b z : Word) : update (cells x w r f b) width z=cells x z r f b := by funext j; cases j <;> rfl
private lemma rU (x w r f b z : Word) : update (cells x w r f b) reversed z=cells x w z f b := by funext j; cases j <;> rfl
private lemma fU (x w r f b z : Word) : update (cells x w r f b) flag z=cells x w r z b := by funext j; cases j <;> rfl
private lemma bU (x w r f b z : Word) : update (cells x w r f b) word z=cells x w r f z := by funext j; cases j <;> rfl
private def headerBody : Program R := .cases io .skip .skip (.seq (.push width true) (.push flag true))
private def header : Program R := .loop flag headerBody headerBody
private def bitBody : Program R := .cases io .skip (.push reversed false) (.push reversed true)
private def bitsLoop : Program R := .loop width bitBody bitBody
private def decode : Program R := .seq (.push flag true) (.seq header (.seq bitsLoop
  (.seq (reverseMove reversed word) (quoteMove word io reversed))))

private lemma readH (n : ℕ) (rest : Word) : ∀ a : ℕ,
    Runs header (cells (List.replicate n true ++ false::rest) (List.replicate a true) [] [true] [])
      (cells rest (List.replicate (n+a) true) [] [] []) (4*n+4) := by
  induction n with
  | zero =>
    intro a
    let s := cells (false::rest) (List.replicate a true) [] [] []
    have bd : Runs headerBody s (cells rest (List.replicate a true) [] [] []) 2 := by
      apply Runs.cases_false (k := io) (s := s) (xs := rest) rfl
      dsimp only [s]; rw [iU]; exact Runs.skip _
    have ed : Runs header (cells rest (List.replicate a true) [] [] []) (cells rest (List.replicate a true) [] [] []) 1 :=
      Runs.loop_nil rfl
    have h := Runs.loop_true (k := flag) (p := headerBody) (q := headerBody)
      (s := cells (false::rest) (List.replicate a true) [] [true] []) (xs := []) rfl
      (by simpa only [fU,s,List.cons_append] using bd) ed
    simpa [header] using h
  | succ n ih =>
    intro a
    let rest' := List.replicate n true++false::rest
    let s := cells (true::rest') (List.replicate a true) [] [] []
    have bd : Runs headerBody s (cells rest' (List.replicate (a+1) true) [] [true] []) 3 := by
      apply Runs.cases_true (k := io) (s := s) (xs := rest') rfl
      dsimp only [s]; rw [iU]
      have u := Runs.push (cells rest' (List.replicate a true) [] [] []) width true
      simp only [cells,wU] at u
      have v := Runs.push (cells rest' (true::List.replicate a true) [] [] []) flag true
      simp only [cells,fU] at v
      simpa only [List.replicate_succ] using Runs.seq u v
    have ed := ih (a+1)
    have h := Runs.loop_true (k := flag) (p := headerBody) (q := headerBody)
      (s := cells (true::rest') (List.replicate a true) [] [true] []) (xs := []) rfl
      (by simpa only [fU,s,List.cons_append] using bd) ed
    rw [show (4*n+4)+3+1=4*(n+1)+4 by omega,show n+(a+1)=n+1+a by omega] at h
    simpa only [header,rest',List.replicate_succ,List.cons_append] using h

private lemma readB (x : Word) (tail : Word) : ∀ v : Word,
    Runs bitsLoop (cells (x++tail) (List.replicate x.length true) v [] [])
      (cells tail [] (x.reverse++v) [] []) (3*x.length+1) := by
  induction x with
  | nil => intro v; exact Runs.loop_nil rfl
  | cons b x ih =>
    intro v
    let s := cells (b::(x++tail)) (List.replicate x.length true) v [] []
    have bd : Runs bitBody s (cells (x++tail) (List.replicate x.length true) (b::v) [] []) 2 := by
      cases b
      · apply Runs.cases_false (k := io) (s := s) (xs := x++tail) rfl
        dsimp only [s]; rw [iU]; simpa only [cells,rU] using Runs.push (cells (x++tail) (List.replicate x.length true) v [] []) reversed false
      · apply Runs.cases_true (k := io) (s := s) (xs := x++tail) rfl
        dsimp only [s]; rw [iU]; simpa only [cells,rU] using Runs.push (cells (x++tail) (List.replicate x.length true) v [] []) reversed true
    have h := Runs.loop_true (k := width) (p := bitBody) (q := bitBody)
      (s := cells ((b::x)++tail) (List.replicate (b::x).length true) v [] []) (xs := List.replicate x.length true)
      (by simp [cells,List.replicate_succ]) (by simpa only [wU,s,List.cons_append] using bd) (ih (b::v))
    rw [show (3*x.length+1)+2+1=3*(b::x).length+1 by simp; omega] at h
    simpa [bitsLoop,List.reverse_cons,List.append_assoc] using h

private lemma decoderRun (x suf : Word) :
    Runs decode (singletonStore io (field x++suf)) (singletonStore io (quoteBits x++suf)) (16*x.length+12) := by
  have h0 := Runs.push (cells (field x++suf) [] [] [] []) flag true
  simp only [cells,fU] at h0
  have h1 := readH x.length (x++suf) 0
  simp only [Nat.add_zero,List.replicate_zero] at h1
  have hs : field x++suf=List.replicate x.length true++false::(x++suf) := by simp [field,List.append_assoc]
  rw [← hs] at h1
  have h2 := readB x suf []
  simp only [List.append_nil] at h2
  have h3 := reverseMove_runs reversed word (by decide) (cells suf [] x.reverse [] [])
  simp only [rU,bU,cells,List.reverse_reverse,List.length_reverse,List.append_nil] at h3
  have h4 := quoteMove_runs word io reversed (by decide) (by decide) (by decide) (cells suf [] [] [] x) rfl
  simp only [bU,iU,cells] at h4
  have single (v : Word) : singletonStore io v = cells v [] [] [] [] := by funext j; cases j <;> rfl
  rw [single,single]
  have run := Runs.seq h0 (Runs.seq h1 (Runs.seq h2 (Runs.seq h3 h4)))
  change Runs (.seq _ (.seq _ (.seq _ (.seq _ _)))) _ _ _
  convert run using 1 <;> first | rfl | ring | omega

private def fieldReader : Procedure (plain Word field) (packed Word id) id where
  K := R
  finiteK := inferInstance
  decideK := inferInstance
  input := io
  output := io
  program := decode
  bound := 16*Polynomial.X+12
  runs z := by
    rcases z with ⟨x,s⟩
    refine ⟨_,?_,decoderRun x s⟩
    simp [plain,field] <;> omega

private def changeCodes {A B C D : Type} {ea : A→Word} {eb : B→Word} {ec : C→Word} {ed : D→Word}
    {f : A→B} (p : Procedure ea eb f) (g : C→A) (h : C→D)
    (input : ∀ x, ea (g x)=ec x) (output : ∀ x, eb (f (g x))=ed (h x)) : Procedure ec ed h :=
  (((p.precompose g).congrEncoding input (fun _ => rfl)).result output)

private def asWord {A B : Type} {ea : A→Word} {eb : B→Word} {f : A→B}
    (p : Procedure ea eb f) : Procedure ea id (fun x => eb (f x)) := p.result (fun _ => rfl)
private def addWords {A : Type} {ea : A→Word} {f g : A→Word} (p : Procedure ea id f) (q : Procedure ea id g) :
    Procedure ea id (fun x => f x++g x) :=
  (Procedure.append.comp (p.pair q)).congrFun (fun _ => rfl)
private def prefixW (v : Word) : Procedure (id : Word→Word) id (fun x => v++x) :=
  (Procedure.prepend id v).result (fun _ => rfl)

private structure Codec {A : Type} (wire rep : A→Word) where
  read : Procedure (plain A wire) (packed A rep) id
  write : Procedure (packed A rep) (plain A wire) id

private def wordCodec : Codec field id where
  read := fieldReader
  write := by
    let l := asWord (Procedure.length.comp (Procedure.first (id : Word→Word) (id : Word→Word)))
    let b := (prefixW [false]).comp Procedure.append
    let p := addWords l b
    exact p.result (fun z => by simp [l,b,plain,field,List.append_assoc,Function.comp_def])

private def boolCodec : Codec Procedure.boolCode Procedure.boolCode where
  read := by
    let p := Procedure.chooseBit (prefixW [true,false,false]) (prefixW [true,true,false])
    exact changeCodes p id id (fun _ => rfl) (fun ⟨b,w⟩ => by cases b <;> rfl)
  write := changeCodes Procedure.append (fun z : Bool×Word => ([z.1],z.2)) id
    (fun _ => rfl) (fun _ => rfl)

private def Codec.on {A C : Type} {wa ea : A→Word} (p : Codec wa ea)
    (f : C→A) (wc ec : C→Word) (hw : ∀ a, wa (f a)=wc a) (he : ∀ a, ea (f a)=ec a) : Codec wc ec where
  read := changeCodes p.read (fun z : C×Word => (f z.1,z.2)) id
    (fun z => by simp [plain,hw]) (fun z => by simp [packed,prodCode,he])
  write := changeCodes p.write (fun z : C×Word => (f z.1,z.2)) id
    (fun z => by simp [packed,prodCode,he]) (fun z => by simp [plain,hw])

private def natCodec : Codec encodeNat Nat.bits :=
  wordCodec.on Nat.bits encodeNat Nat.bits (fun _ => by simp [field,encodeNat,List.append_assoc]) (fun _ => rfl)

private def assocP {A B C : Type} (a : A→Word) (b : B→Word) (c : C→Word) :
    Procedure (prodCode a (prodCode b c)) (prodCode (prodCode a b) c)
      (fun z : A×B×C => ((z.1,z.2.1),z.2.2)) := by
  let fst := Procedure.first a (prodCode b c)
  let rest := Procedure.second a (prodCode b c)
  exact (((fst.pair ((Procedure.first b c).comp rest)).pair ((Procedure.second b c).comp rest))).congrFun
    (fun _ => rfl)
private def unassocP {A B C : Type} (a : A→Word) (b : B→Word) (c : C→Word) :
    Procedure (prodCode (prodCode a b) c) (prodCode a (prodCode b c))
      (fun z : (A×B)×C => (z.1.1,(z.1.2,z.2))) := by
  let ab := Procedure.first (prodCode a b) c
  let tail := Procedure.second (prodCode a b) c
  exact (((Procedure.first a b).comp ab).pair ((((Procedure.second a b).comp ab).pair tail))).congrFun
    (fun _ => rfl)

private def joinWire {A B : Type} (wa : A→Word) (wb : B→Word) (p : A×B) := wa p.1++wb p.2
private def Codec.prod {A B : Type} {wa ea : A→Word} {wb eb : B→Word}
    (p : Codec wa ea) (q : Codec wb eb) : Codec (joinWire wa wb) (prodCode ea eb) where
  read := by
    let r₁ : Procedure (plain (A×B) (joinWire wa wb)) (prodCode ea (plain B wb))
        (fun z : (A×B)×Word => (z.1.1,(z.1.2,z.2))) :=
      changeCodes p.read (fun z : (A×B)×Word => (z.1.1,wb z.1.2++z.2)) _
        (fun _ => by simp [plain,joinWire,List.append_assoc]) (fun _ => rfl)
    let r₂ := (Procedure.identity ea).parallel q.read
    exact ((assocP ea eb (id : Word→Word)).comp (r₂.comp r₁)).congrFun (fun _ => rfl)
  write := by
    let w₁ := unassocP ea eb (id : Word→Word)
    let w₂ := (Procedure.identity ea).parallel q.write
    let w₃ : Procedure (prodCode ea (plain B wb)) (plain (A×B) (joinWire wa wb))
        (fun z : A×B×Word => ((z.1,z.2.1),z.2.2)) :=
      changeCodes p.write (fun z : A×B×Word => (z.1,wb z.2.1++z.2.2)) _
        (fun _ => rfl) (fun _ => by simp [plain,joinWire,List.append_assoc])
    exact (w₃.comp (w₂.comp w₁)).congrFun (fun _ => rfl)

private def intCodec : Codec encodeInt intCode :=
  (boolCodec.prod natCodec).on intData encodeInt intCode (fun _ => rfl) (fun _ => rfl)
private def ratCodec : Codec encodeRat ratCode :=
  (intCodec.prod natCodec).on (fun q : ℚ => (q.num,q.den)) encodeRat ratCode (fun _ => rfl) (fun _ => rfl)

private def Codec.readAll {A : Type} {wa ea : A→Word} (p : Codec wa ea) : Procedure wa ea id := by
  let pp := (Procedure.first ea (id : Word→Word)).comp p.read
  exact changeCodes pp (fun a : A => (a,([]:Word))) id (fun _ => by simp [plain]) (fun _ => rfl)
private def Codec.writeAll {A : Type} {wa ea : A→Word} (p : Codec wa ea) : Procedure ea wa id := by
  let q := (Procedure.identity ea).pair (Procedure.constant ea (id : Word→Word) ([]:Word))
  exact (p.write.comp q).result (fun _ => by simp [q,plain,Function.comp_def])


end
end PackingCodecs

open PackingCodecs


theorem solution :
    (Nonempty (Procedure (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2)
      (prodCode Nat.bits (id : List Bool → List Bool)) id) ∧
     Nonempty (Procedure (prodCode Nat.bits (id : List Bool → List Bool))
      (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) id)) ∧
    (Nonempty (Procedure (fun p : ℤ × List Bool => encodeInt p.1 ++ p.2)
      (prodCode intCode (id : List Bool → List Bool)) id) ∧
     Nonempty (Procedure (prodCode intCode (id : List Bool → List Bool))
      (fun p : ℤ × List Bool => encodeInt p.1 ++ p.2) id)) ∧
    (Nonempty (Procedure (fun p : ℚ × List Bool => encodeRat p.1 ++ p.2)
      (prodCode ratCode (id : List Bool → List Bool)) id) ∧
     Nonempty (Procedure (prodCode ratCode (id : List Bool → List Bool))
      (fun p : ℚ × List Bool => encodeRat p.1 ++ p.2) id)) ∧
    (∀ (f : ℚ × ℚ → ℚ), Procedure (prodCode ratCode ratCode) ratCode f →
      ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ a b : ℚ,
        HMBinPacking.OutputsWithin M (encodeRat a ++ encodeRat b) (encodeRat (f (a,b)))
          (p.eval (encodeRat a ++ encodeRat b).length + 1)) := by
  refine ⟨⟨⟨natCodec.read⟩,⟨natCodec.write⟩⟩,⟨⟨intCodec.read⟩,⟨intCodec.write⟩⟩,
    ⟨⟨ratCodec.read⟩,⟨ratCodec.write⟩⟩,?_⟩
  intro f op
  let p := ratCodec.writeAll.comp (op.comp (ratCodec.prod ratCodec).readAll)
  obtain ⟨m,hm⟩ := BinaryTM2.run_bitstack_procedure p
  exact ⟨m,p.bound,fun a b => hm (a,b)⟩
