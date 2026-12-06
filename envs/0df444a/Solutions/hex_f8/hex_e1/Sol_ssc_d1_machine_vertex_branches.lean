-- Prove2me | solution 1 for ssc_d1_machine_vertex_branches
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:57.198009+00:00
-- url     : https://prove2.me/submissions/d91531bb-a17c-4d2a-9130-8d9c0ab6d6d0

import Definitions.hex_db.hex_8f.Def_SscVertexContracts
import Theorems.hex_37.hex_47.Thm_ssc_d1_machine_original_value
import Theorems.hex_cf.hex_b3.Thm_ssc_d1_machine_packet_vertex
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial

open Ssc Ssc.D1 Ssc.D1.VertexCall Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 8192
attribute [local irreducible] PacketVertex.routine OriginalValue.routine WordCall.setup WordCall.finish

private theorem onOriginal {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (v : Vertex I) (ps : List (Fin n)) (x : Fin n→Bool) (tail : List Bool) (s : Store VertexCall.Size) (B : ℕ),
    let tag := OriginalFetch.tag I d k v
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → InputWords I w x k q s → ps.length=(ports I v).length → s (arg 0)=tag.withPorts ps++tail →
    Runs (parts M .old) (B^D) (B^D*2^W) s tail (encodedValue I entry w mon q tag (ps.map x)) := by
  obtain ⟨d0,e0,old⟩ := ssc_d1_machine_original_value M
  obtain ⟨f,cap⟩ := OriginalBudget.polynomial d0 e0
  obtain ⟨D,wrap⟩ := windowRun original.inner (WordCall.setup original) (OriginalValue.routine M) (WordCall.finish original)
    (WordCall.polys original).1 (WordCall.polys original).2 f
  refine ⟨D,?_⟩
  intro n d k q A b W I entry ev w mon v ps x tail s B
  dsimp only
  intro positive length_ exponent_ size big fits env arity raw
  let small := (WordCall.setup original).proc.result s ∘ original.inner
  let tag := OriginalFetch.tag I d k v
  let bytes := encodedValue I entry w mon q tag (ps.map x)
  let post (o : Store 32) := o 0=tail ∧ o 20=bytes
  have at_ (i : Fin 32) (j : Fin 9) (h : Wiring.lookup i original.inputs=some j) : small i=s (arg j) := WordCall.input original s h
  have dim := (ssc_d1_word_polynomial (R:=ℤ) w).2.1
  have cost (H : ℕ) (hb : B≤H) (large : 2≤H) (fit : Fits small H) :
      ∃ (t : ℕ) (o : Store 32),t≤H^f*2^W ∧ (OriginalValue.routine M).Returns (H^f)
        (ListRegisterProgram.wordStore small) t (ListRegisterProgram.wordStore o) ∧ post o := by
    obtain ⟨tv,t,o,evalTime,time_,trace,next,_,_,ans⟩ := old mon I entry ev v ps x tail small H dim positive length_ large fit arity
      ((at_ 0 0 rfl).trans raw) ((at_ 1 2 rfl).trans env.network) ((at_ 11 1 rfl).trans env.assignment)
      ((congrArg List.length (at_ 16 6 rfl)).trans env.source) ((congrArg List.length (at_ 17 5 rfl)).trans env.current)
      ((congrArg List.length (at_ 18 8 rfl)).trans env.row) ((congrArg List.length (at_ 19 4 rfl)).trans env.truncation)
    have ⟨room,elapsed⟩ := OriginalBudget.bounds (p:=d0) (e:=e0) (size.trans hb) (OriginalBudget.nativeBound evalTime exponent_) time_
    have upper := cap H large
    refine ⟨t,o,elapsed.trans (Nat.mul_le_mul_right _ upper),widen _ trace (room.trans upper),next,?_⟩
    change o 20=encodedValue I entry w mon q (OriginalFetch.tag I d k v) (ps.map x)
    unfold encodedValue; rw [originalFrozen]; exact ans
  obtain ⟨t,o,ht,trace,r⟩ := wrap s post big fits cost
  exact ⟨t,_,ht,trace,returned original rfl 0 20 rfl s o tail bytes r.1 r.2⟩

private theorem onPacket : ∃ D : ℕ,∀ {l r n d k} (q p m : ℕ) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (T : PacketTable (SampleBlock d k (p+1)) m) (ps : List (Fin n)) (x : Fin n→Bool) (tail : List Bool) (s : Store VertexCall.Size) (B : ℕ),
    let tag := VertexRecord.packet (l:=l) (r:=r) (p+1) m T
    let f := wordPolynomial (R:=ℤ) w
    let low := RingCode.bitVector (p:=p+1) w
    let v := freezeEntry mon (k+1) (p+1) (RingCode.decodeTower f (p+1) ((RingCode.tower (t:=k) (p+1) low).packetAt
      (RingCode.towerScalar low 1) T (ps.map x)))
    2≤B → Fits s B → s (arg 0)=tag.withPorts ps++tail → s (arg 1)=List.ofFn x →
    s (arg 3)=List.ofFn w → (s (arg 4)).length=k+1 → (s (arg 5)).length=q →
    Runs (WordCall.routine packet PacketVertex.routine) (B^D) (B^D*2^(choiceBits T.rows.length m)) s tail
      ((TapeCodec.block d k q).write (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) v))) := by
  obtain ⟨e,evaluate⟩ := ssc_d1_machine_packet_vertex
  obtain ⟨D,wrap⟩ := windowRun packet.inner (WordCall.setup packet) PacketVertex.routine (WordCall.finish packet)
    (WordCall.polys packet).1 (WordCall.polys packet).2 e
  refine ⟨D,?_⟩
  intro l r n d k q p m w mon T ps x tail s B tag f low v big fit raw assignment modulus order width
  let small := (WordCall.setup packet).proc.result s ∘ packet.inner
  let bytes := (TapeCodec.block d k q).write (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) v))
  let post (o : Store PacketInstall.Size) := PacketVertex.Result small o tail bytes
  have at_ (i : Fin 32) (j : Fin 9) (h : Wiring.lookup (PacketInstall.caller i) packet.inputs=some j) :
      small (PacketInstall.caller i)=s (arg j) := WordCall.input packet s h
  obtain ⟨t,o,ht,trace,returned_⟩ := wrap s post big fit (W:=choiceBits T.rows.length m) (fun H _ large fits=>
    evaluate (l:=l) (r:=r) p q m w mon T ps x tail small H large fits ((at_ 0 0 rfl).trans raw)
      ((at_ 1 1 rfl).trans assignment) ((at_ 8 3 rfl).trans modulus) ((congrArg List.length (at_ 9 4 rfl)).trans order)
      ((congrArg List.length (at_ 10 5 rfl)).trans width))
  exact ⟨t,_,ht,trace,returned packet rfl _ _ rfl s o tail bytes returned_.cursor returned_.coefficient⟩

/-- The two branches share a nine-word interface and clear private scratch space on
return. Their worst-case polynomial factors are uniform in the input and its precision. -/
theorem solution {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (tag : VertexRecord I.left I.right d k) (ps : List (Fin n)) (x : Fin n→Bool) (tail : List Bool) (s : Store VertexCall.Size) (B : ℕ),
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → InputWords I w x k q s → WellFormed I ps.length tag → s (arg 0)=tag.withPorts ps++tail →
    Runs (parts M (kind tag)) (B^D) (B^D*2^(exponent W tag)) s tail (encodedValue I entry w mon q tag (ps.map x)) := by
  obtain ⟨d1,old⟩ := onOriginal M
  obtain ⟨d2,packet_⟩ := onPacket
  refine ⟨max d1 d2,?_⟩
  intro n d k q A b W I entry ev w mon tag ps x tail s B pos order enough size big fit env good raw
  have liftRun {P : Routine (VertexCall.Size+3)} {z bits div_} (i : ℕ) (le : i≤max d1 d2)
      (got : Runs P (B^i) (B^i*2^div_) s z bits) : Runs P (B^(max d1 d2)) (B^(max d1 d2)*2^div_) s z bits := by
    obtain ⟨t,out,time_,tr,correct⟩ := got
    have cap := Nat.pow_le_pow_right (show 0<B by omega) le
    exact ⟨t,out,time_.trans (Nat.mul_le_mul_right _ cap),widen _ tr cap,correct⟩
  cases tag with
  | left i => exact liftRun d1 (Nat.le_max_left ..) (old I entry ev w mon (.inl i) ps x tail s B pos order enough size big fit env good raw)
  | right i => exact liftRun d1 (Nat.le_max_left ..) (old I entry ev w mon (.inr i) ps x tail s B pos order enough size big fit env good raw)
  | packet p m T =>
    cases p with
    | zero => exact (Nat.not_lt_zero _ good).elim
    | succ p => exact liftRun d2 (Nat.le_max_right ..) (packet_ (l:=I.left) (r:=I.right) q p m w mon T ps x tail s B
        big fit raw env.assignment env.modulus env.truncation env.current)
