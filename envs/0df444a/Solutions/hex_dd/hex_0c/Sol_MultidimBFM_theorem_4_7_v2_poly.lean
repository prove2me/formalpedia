-- Prove2me | solution 1 for MultidimBFM.theorem_4_7_v2_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:54:36.196146+00:00
-- url     : https://prove2.me/submissions/29f77c3e-7206-4f82-ac76-a382758b8d7a

import Definitions.hex_55.hex_db.Def_MBFM47_C7


namespace P47
open SantaClausNSW.MaxMin MultidimBFM Finset

def b1 : ℕ := prologue.length
def b2 : ℕ := b1 + clen S1
def b3 : ℕ := b2 + 16
def b4 : ℕ := b3 + clen S2
def b5 : ℕ := b4 + 1
def PLc : ℕ := b5 + clen S3

def PP : Program :=
  prologue ++ comp S1 b1 ++ coinLoop b2 ++ comp S2 b3 ++ [Instr.sample 31 33 27] ++ comp S3 b5

theorem Asm_clen (S : St) (b : ℕ) : (comp S b).length = clen S := by
  induction S generalizing b with
  | seq s t ihs iht => simp [comp, clen, ihs, iht]
  | ite x y s t ihs iht => simp [comp, clen, ihs, iht, jmp]; omega
  | loop x y s ih => simp [comp, clen, ih, jmp]; omega
  | _ => simp [comp, clen]

theorem Asm_coinLoop_len (b : ℕ) : (coinLoop b).length = 16 := by
  simp [coinLoop, jmp, comp, coinBody, clen]

theorem Asm_PP_len : PP.length = PLc := by
  simp only [PP, PLc, b5, b4, b3, b2, b1, List.length_append, Asm_clen, Asm_coinLoop_len,
    List.length_singleton]

theorem Asm_emb {P pre c post : List Instr} (hP : P = pre ++ c ++ post) {b : ℕ}
    (hb : b = pre.length) : Emb P b c := by
  intro j hj
  subst hP hb
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ hj]

theorem Asm_emb_pro : Emb PP 0 prologue :=
  Asm_emb (pre := []) (post := comp S1 b1 ++ coinLoop b2 ++ comp S2 b3 ++
    [Instr.sample 31 33 27] ++ comp S3 b5) (by simp [PP]) rfl

theorem Asm_emb_S1 : Emb PP b1 (comp S1 b1) :=
  Asm_emb (pre := prologue) (post := coinLoop b2 ++ comp S2 b3 ++
    [Instr.sample 31 33 27] ++ comp S3 b5) (by simp [PP]) rfl

theorem Asm_emb_coin : Emb PP b2 (coinLoop b2) :=
  Asm_emb (pre := prologue ++ comp S1 b1) (post := comp S2 b3 ++
    [Instr.sample 31 33 27] ++ comp S3 b5) (by simp [PP])
    (by simp [b2, b1, Asm_clen])

theorem Asm_emb_S2 : Emb PP b3 (comp S2 b3) :=
  Asm_emb (pre := prologue ++ comp S1 b1 ++ coinLoop b2) (post :=
    [Instr.sample 31 33 27] ++ comp S3 b5) (by simp [PP])
    (by simp [b3, b2, b1, Asm_clen, Asm_coinLoop_len]; omega)

theorem Asm_emb_S3 : Emb PP b5 (comp S3 b5) :=
  Asm_emb (pre := prologue ++ comp S1 b1 ++ coinLoop b2 ++ comp S2 b3 ++
    [Instr.sample 31 33 27]) (post := []) (by simp [PP])
    (by simp [b5, b4, b3, b2, b1, Asm_clen, Asm_coinLoop_len]; omega)

theorem Asm_get_sample : PP.getD b4 Instr.halt = Instr.sample 31 33 27 := by
  have h := Asm_emb (P := PP) (pre := prologue ++ comp S1 b1 ++ coinLoop b2 ++ comp S2 b3)
    (c := [Instr.sample 31 33 27]) (post := comp S3 b5) (by simp [PP])
    (b := b4) (by simp [b4, b3, b2, b1, Asm_clen, Asm_coinLoop_len]; omega)
  have := h 0 (by simp)
  simpa using this

theorem Asm_get_halt : PP.getD PLc Instr.halt = Instr.halt := by
  rw [List.getD_eq_default _ _ (by rw [Asm_PP_len])]

theorem Asm_MemRel_set31 {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m)
    (x : ℚ) (w : ℕ) :
    MemRel L { h with sc := Function.update h.sc 31 x, w := w } (m.set 31 x) := by
  obtain ⟨hsc, h32, h33, h34, har, hqb, hrb, hol, hout⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases e : j = 31
    · subst e; simp [Memory.set]
    · have : (j : ℤ) ≠ 31 := by omega
      simp [Memory.set, this, Function.update, e, hsc j hj]
  · simp [Memory.set, h32]
  · simp [Memory.set, h33]
  · simp [Memory.set, h34]
  · intro o ho i hi
    have : (L.H : ℤ) + 16 * (i : ℤ) + (o : ℤ) ≠ 31 := by omega
    simp [Memory.set, this, har o ho i hi]
  · intro t ht
    have : (L.QB : ℤ) + (t : ℤ) ≠ 31 := by omega
    simp [Memory.set, this, hqb t ht]
  · intro t ht
    have : (L.RB : ℤ) + (t : ℤ) ≠ 31 := by omega
    simp [Memory.set, this, hrb t ht]
  · simp [Memory.set, hol]
  · intro t ht
    have : (-2 : ℤ) - (t : ℤ) ≠ 31 := by omega
    simp [Memory.set, this, hout t ht]

theorem Asm_S2Post_upd {L : Lay} {O : Oracle} {n k : ℕ} {owner : Fin n → Fin k} {B : ℚ}
    {r : Fin n → Bool} {h : HS} (hp : S2Post L O owner B r h) (x : ℚ) (w : ℕ) :
    S2Post L O owner B r { h with sc := Function.update h.sc 31 x, w := w } := by
  obtain ⟨hc, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
  obtain ⟨c1, c2, c3, c4⟩ := hc
  refine ⟨⟨?_, ?_, ?_, c4⟩, ?_, ?_, h4, h5, h6, h7, ?_, h9, ?_, h11, h12, h13⟩ <;>
    simp_all [Function.update, rN, rONE, rZERO, rK, rB, rKAP, rDN]

theorem Asm_sampleLaw_mem {l : List ℚ} (hv : (∀ q ∈ l, 0 ≤ q) ∧ l.sum = 1) {t : ℤ}
    (ht : t ∈ (sampleLaw l).support) : 0 ≤ t ∧ t < l.length := by
  have hs : (∑ t : Fin l.length, ENNReal.ofReal ((l.get t : ℚ) : ℝ)) = 1 ∧ ∀ q ∈ l, 0 ≤ q := by
    refine ⟨?_, hv.1⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := hv.1 _ (List.get_mem l i); exact_mod_cast this)]
    have : (∑ i : Fin l.length, ((l.get i : ℚ) : ℝ)) = 1 := by
      have h1 : (∑ i : Fin l.length, l.get i) = l.sum := by
        rw [← List.sum_ofFn, List.ofFn_get]
      have : ((∑ i : Fin l.length, l.get i : ℚ) : ℝ) = 1 := by rw [h1, hv.2]; simp
      push_cast at this; exact this
    rw [this, ENNReal.ofReal_one]
  rw [sampleLaw, dif_pos hs, PMF.support_map] at ht
  obtain ⟨y, hy, rfl⟩ := ht
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  have := (PMF.mem_support_pure_iff _ _).1 ha
  subst this
  exact ⟨by simp, by simp⟩

theorem Asm_bZ_le (z : ℤ) : bitSizeZ z ≤ z.natAbs := by
  unfold bitSizeZ; exact Nat.size_le.2 (Nat.lt_two_pow_self)

theorem Asm_bQ_nat (x : ℕ) : bitSizeQ (x : ℚ) = Nat.size x + 1 := by
  simp [bitSizeQ, Nat.size_one]

theorem Asm_mem_bits {q : ℚ} {l : List ℚ} (h : q ∈ l) : bitSizeQ q ≤ listBits l := by
  unfold listBits
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := bitSizeQ) h)
  omega

theorem Asm_mechInput_len {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    (mechInput owner σ B).length = n + 4 := by
  simp [mechInput, headerInput]

theorem Asm_len_bits (l : List ℚ) : l.length ≤ listBits l := by unfold listBits; omega

def Mof {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) : ℕ :=
  σ + listBits (mechInput owner σ B) + PLc

theorem Asm_M_facts {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    n + 4 ≤ Mof owner σ B ∧ σ ≤ Mof owner σ B ∧ PLc ≤ Mof owner σ B ∧
    listBits (mechInput owner σ B) ≤ Mof owner σ B ∧
    bitSizeQ B ≤ Mof owner σ B ∧ bitSizeQ (k : ℚ) ≤ Mof owner σ B ∧
    bitSizeQ (σ : ℚ) ≤ Mof owner σ B := by
  have hl := Asm_len_bits (mechInput owner σ B)
  rw [Asm_mechInput_len] at hl
  have hB : bitSizeQ B ≤ listBits (mechInput owner σ B) :=
    Asm_mem_bits (by simp [mechInput])
  have hk : bitSizeQ (k : ℚ) ≤ listBits (mechInput owner σ B) :=
    Asm_mem_bits (by simp [mechInput, headerInput])
  have hs : bitSizeQ (σ : ℚ) ≤ listBits (mechInput owner σ B) :=
    Asm_mem_bits (by simp [mechInput, headerInput])
  unfold Mof; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem Asm_AW {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    (layOf n k PLc).AW ≤ Mof owner σ B + 9 := by
  obtain ⟨h1, -, -, -, -, hk, -⟩ := Asm_M_facts owner σ B
  set M := Mof owner σ B
  rw [Asm_bQ_nat] at hk
  have hk2 : k < 2 ^ M := lt_of_lt_of_le (Nat.lt_size_self k)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn2 : n < 2 ^ M := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
  have h1M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  unfold Lay.AW layOf
  apply Nat.size_le.2
  simp only
  rw [pow_add]
  nlinarith

theorem Asm_QB {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    Nat.size (layOf n k PLc).QB ≤ Mof owner σ B + 9 := by
  have := Asm_AW owner σ B
  unfold Lay.AW at this
  refine le_trans (Nat.size_le_size ?_) this
  simp [layOf]; omega

theorem Asm_CW {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    (layOf n k PLc).CW ≤ 100 * Mof owner σ B + 1000 := by
  have h1 := Asm_AW owner σ B
  obtain ⟨-, -, h3, -⟩ := Asm_M_facts owner σ B
  have h4 : Nat.size (layOf n k PLc).PL ≤ PLc := Nat.size_le.2 Nat.lt_two_pow_self
  unfold Lay.CW; omega

def castR {n : ℕ} (r : Fin (n - 0) → Bool) : Fin n → Bool := fun e => r ⟨e.1, by omega⟩

theorem Asm_distr_len {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k) :
    (distr O owner B ω).length ≤ 2 := by
  unfold distr; split_ifs <;> simp

theorem Asm_outr_len {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (ω : Split k)
    (t : ℤ) : (outr O owner B ω t).length = n + k := by
  simp [outr, encSet]

theorem Asm_range_getD (l : List ℚ) : (List.range l.length).map (fun t => l.getD t 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

noncomputable def muP {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) : PMF (List ℚ) :=
  (PMF.uniformOfFintype (Fin (n - 0) → Bool)).bind (fun r =>
    (sampleLaw (distr O owner B (splitOf owner (castR r)))).bind (fun t =>
      PMF.pure (outr O owner B (splitOf owner (castR r)) t)))

theorem Asm_total (X : ℕ) (hX : 1000 ≤ X) (a b c d e f : ℕ) (ha : a ≤ X ^ 3) (hb : b ≤ X ^ 5)
    (hc : c ≤ X ^ 3) (hd : d ≤ X ^ 15) (he : e ≤ X ^ 6 + X + 200) (hf : f ≤ X ^ 10) :
    a + b + c + d + e + f + 1 ≤ X ^ 16 := by
  have h1 : ∀ j ≤ 15, X ^ j ≤ X ^ 15 := fun j hj => Nat.pow_le_pow_right (by omega) hj
  have h3 := h1 3 (by omega); have h5 := h1 5 (by omega); have h6 := h1 6 (by omega)
  have h10 := h1 10 (by omega); have h1' := h1 1 (by omega)
  have h0 : 1 ≤ X ^ 15 := Nat.one_le_pow _ _ (by omega)
  have : X ^ 16 = X * X ^ 15 := by ring
  rw [this]; simp only [pow_one] at h1'
  nlinarith

theorem Asm_readList_qb {L : Lay} {h : HS} {m : Memory} (hm : MemRel L h m) {n : ℕ}
    (hn : n ≤ L.N) : readList m (L.QB : ℤ) n = qList h n := by
  simp [readList, qList]
  rw [List.map_flatMap]
  have e : ∀ (l : List ℕ) (g : ℕ → ℚ), List.flatMap (fun a => [g a]) l = l.map g := by
    intro l g; induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [List.map_cons, List.map_nil]
  rw [e]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  exact hm.2.2.2.2.2.1 t (by omega)

theorem Asm_outList (m : Memory) (N : ℕ) (g : ℕ → ℚ) (h1 : m (-1) = (N : ℚ))
    (h : ∀ t < N, m (-2 - (t:ℤ)) = g t) : outList m = (List.range N).map g := by
  unfold outList
  rw [h1]
  simp only [Int.floor_natCast, Int.toNat_natCast]
  simp
  rw [List.map_flatMap]
  have e : ∀ (l : List ℕ) (g : ℕ → ℚ), List.flatMap (fun a => [g a]) l = l.map g := by
    intro l g; induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [List.map_cons, List.map_nil]
  rw [e]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  rw [show -(t : ℤ) - 2 = -2 - (t : ℤ) by ring]
  exact h t ht

theorem Asm_poly_a (M : ℕ) : 1000 * (M + 5) * (4 * M + 19) ≤ (M + 1000) ^ 3 := by
  nlinarith [sq_nonneg M]

theorem Asm_poly_b (M : ℕ) :
    (M + 1) * (4 * (100 * M + 1000) + 200 + 2 * (M + 1)) ≤ (M + 1000) ^ 3 := by
  nlinarith [sq_nonneg M]

set_option maxHeartbeats 1000000 in
theorem Asm_chain {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsDemandOracleFamily owner C v orc) (c : Profile n k) (hcC : InClass C c) (σ : ℕ)
    (hrat : IsRatInstance σ v c) :
    Ev PP (orc c) (initState (mechInput owner σ B)) (muP (orc c) owner B)
      ((Mof owner σ B + 1000) ^ 16) := by
  set O := orc c with hOdef
  set M := Mof owner σ B with hMdef
  set L := layOf n k PLc with hLdef
  have hL : L.ok := layOf_ok n k PLc
  have hO : IsInstanceOracle owner v c O := horc.2 c hcC ⟨σ, hrat⟩
  have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i (c i) (hcC i)
  obtain ⟨hn4, hσM, hPLM, hlbM, hBb, hkb, hσb⟩ := Asm_M_facts owner σ B
  have hnM : n ≤ M := by omega
  have hCW : L.CW ≤ 100 * M + 1000 := Asm_CW owner σ B
  have hAW : L.AW ≤ M + 9 := Asm_AW owner σ B
  have hLN : L.N = n + k + 8 := rfl

  obtain ⟨t0, s0, hrun0, hpc0, hrel0, hw0⟩ := prologue_spec (O := O) Asm_emb_pro PLc
    (by rw [← Asm_PP_len]; simp [PP]) (mechInput owner σ B) n k (Asm_mechInput_len owner σ B)
    (by simp [mechInput, headerInput]) (by simp [mechInput, headerInput])
  apply Ev_det hrun0

  obtain ⟨h1, ⟨f1, he1⟩, hctx1, hK1, hB1, hown1, hLD1, h29, h30, hout1, holen1, hw1⟩ :=
    S1_spec L O hk owner σ B s0.work hLN M hnM hCW hBb hkb hσb
  refine Ev_sim L hL he1 Asm_emb_S1 (by show b1 + clen S1 ≤ PLc; simp only [PLc, b5, b4, b3, b2]; omega) hrel0 hpc0 ?_
  intro s1 hrel1 hpc1

  refine coinLoop_ev L hL Asm_emb_coin (by rw [Asm_coinLoop_len]; simp [L, layOf, PLc, b5, b4, b3]; omega)
    hrel1 (by rw [hpc1]; rfl) 0 n (by simpa using h29) h30 (Nat.zero_le _) (by simp [L, layOf]; omega)
    _ _ ?_
  intro r h2 hcp s2 hrel2 hpc2
  obtain ⟨c29, csc, car, cqb, crb, cout, colen, cw⟩ := hcp
  have hctx2 : Ctx L n h2 := ⟨by rw [csc _ (by decide) (by decide) (by decide)]; exact hctx1.hn,
    by rw [csc _ (by decide) (by decide) (by decide)]; exact hctx1.h1,
    by rw [csc _ (by decide) (by decide) (by decide)]; exact hctx1.h0, hctx1.hN⟩
  have hK2 : h2.sc rK = (k : ℚ) := by rw [csc _ (by decide) (by decide) (by decide)]; exact hK1
  have hB2 : h2.sc rB = B := by rw [csc _ (by decide) (by decide) (by decide)]; exact hB1
  have hown2 : OwnArr h2 owner := fun e => by rw [car]; simp [aOWN]; exact hown1 e
  have hLD2 : ∀ e : Fin n, h2.ar aLD e = ((leader owner e : ℕ) : ℚ) :=
    fun e => by rw [car]; simp [aLD]; exact hLD1 e
  have hCN2 : ∀ e : Fin n, h2.ar aCN e = if castR r e then 1 else 0 := by
    intro e
    rw [car]
    have he : (e : ℕ) < n := e.2
    simp [aCN, bitAt, castR, he]; rfl
  obtain ⟨h3, ⟨f3, he3⟩, hpost3, hw3⟩ := S2_spec L hk owner v hv c hcf σ hrat O hO B hB (castR r)
    h2 hctx2 hK2 hB2 hown2 hLD2 hCN2 (by rw [cout, hout1]) (by rw [colen, holen1]) hLN M hnM hσM
    hCW hBb hkb
  refine Ev_sim L hL he3 Asm_emb_S2 (by show b3 + clen S2 ≤ PLc; simp only [PLc, b5, b4]; omega) hrel2
    (by rw [hpc2, Asm_coinLoop_len]; rfl) ?_
  intro s3 hrel3 hpc3

  set d := distr O owner B (splitOf owner (castR r)) with hd
  have hdv := distr_valid hk owner C hC v hv B hB orc horc c hcC σ hrat (splitOf owner (castR r))
  have hdl : d.length ≤ 2 := Asm_distr_len _ _ _ _
  have hm3 := hrel3.2.2
  have hmem33 : s3.mem 33 = (L.QB : ℚ) := hm3.2.2.1
  have hmem27 : s3.mem 27 = (d.length : ℚ) := by
    rw [show (27 : ℤ) = ((27 : ℕ) : ℤ) by rfl, hm3.1 27 (by norm_num)]; exact hpost3.2.2.2.2.2.2.2.2.2.1
  have key : readList s3.mem ⌊s3.mem 33⌋ (⌊s3.mem 27⌋).toNat = d := by
    rw [hmem33, hmem27]
    simp only [Int.floor_natCast, Int.toNat_natCast]
    rw [Asm_readList_qb hm3 (by simp [L, layOf]; omega)]
    conv_rhs => rw [← Asm_range_getD d]
    unfold qList
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    exact hpost3.2.2.2.2.2.2.2.2.2.2.1 t ht
  have hpcS : PP.getD s3.pc Instr.halt = Instr.sample 31 33 27 := by
    rw [hpc3]; exact Asm_get_sample
  suffices hcont : ∀ t ∈ (sampleLaw (readList s3.mem ⌊s3.mem 33⌋ (⌊s3.mem 27⌋).toNat)).support,
      Ev PP O (sampleNext s3 31 33 27 t) (PMF.pure (outr O owner B (splitOf owner (castR r)) t))
        ((M + 1000) ^ 16) by
    have hEv := Ev_sample (bd := (M + 1000) ^ 16) hpcS hrel3.1
      (fun t => PMF.pure (outr O owner B (splitOf owner (castR r)) t)) hcont
    rw [key] at hEv; exact hEv
  intro t ht
  rw [key] at ht
  obtain ⟨ht0, ht1⟩ := Asm_sampleLaw_mem hdv ht
  set s4 := sampleNext s3 31 33 27 t with hs4
  set h4 : HS := { h3 with sc := Function.update h3.sc 31 (t : ℚ), w := s4.work } with hh4
  have hrel4 : RelS L h4 s4 := ⟨hrel3.1, le_refl _, Asm_MemRel_set31 hL hm3 _ _⟩
  obtain ⟨h5, ⟨f5, he5⟩, hout5, holen5, hw5⟩ := S3_spec L hk owner v hv c hcf σ hrat O hO B hB
    (castR r) h4 (Asm_S2Post_upd hpost3 _ _) t (by simp [h4]) ⟨ht0, ht1⟩ hLN M hnM hσM hCW hBb hkb
  refine Ev_sim L hL he5 Asm_emb_S3 (by show b5 + clen S3 ≤ PLc; exact le_refl _) hrel4 (by show s3.pc + 1 = b5; rw [hpc3]; rfl) ?_
  intro s5 hrel5 hpc5

  have hout : outList s5.mem = outr O owner B (splitOf owner (castR r)) t := by
    have hm5 := hrel5.2.2
    conv_rhs => rw [← Asm_range_getD (outr O owner B (splitOf owner (castR r)) t),
      Asm_outr_len]
    refine Asm_outList _ _ _ (by rw [hm5.2.2.2.2.2.2.2.1, holen5]) (fun j hj => ?_)
    rw [hm5.2.2.2.2.2.2.2.2 j (by simp [L, layOf]; omega)]
    exact hout5 j hj
  rw [← hout]
  apply Ev_halt (by rw [hpc5]; exact Asm_get_halt) hrel5.1

  have hdb := (MnF_distr_bits owner v hv c hcf σ hrat O hO B hB M hnM hσM hBb (castR r)).1
  have hw4 : s4.work ≤ s3.work + M + 1 + 200 + (M + 1000) ^ 6 := by
    simp only [s4, sampleNext]
    rw [key, hmem33, hmem27]
    have e1 := Asm_bZ_le 31; have e2 := Asm_bZ_le 33; have e3 := Asm_bZ_le 27
    have e4 := Asm_bZ_le t
    have e5 : bitSizeQ (L.QB : ℚ) ≤ M + 10 := by
      rw [Asm_bQ_nat]; have := Asm_QB owner σ B; rw [← hLdef] at this; omega
    have e6 : bitSizeQ (d.length : ℚ) ≤ 3 := by
      rw [Asm_bQ_nat]; have : Nat.size d.length ≤ 2 := Nat.size_le.2 (by
        calc d.length ≤ 2 := hdl
          _ < 2 ^ 2 := by norm_num)
      omega
    have h2 : (d.length : ℤ) ≤ 2 := by exact_mod_cast hdl
    have : t.natAbs ≤ 1 := by
      have a2 : t < (d.length : ℤ) := ht1; omega
    rw [← hd] at hdb
    norm_num at e1 e2 e3
    omega
  have hs3w := hrel3.2.1
  have hs5w := hrel5.2.1
  have hX : 1000 ≤ M + 1000 := by omega
  have hW0 : s0.work ≤ (M + 1000) ^ 3 := by
    refine le_trans hw0 ?_
    have hsz : Nat.size PLc ≤ M := le_trans (Nat.size_le.2 Nat.lt_two_pow_self) hPLM
    have : 1000 * (n + 5) * (L.AW + listBits (mechInput owner σ B) + Nat.size PLc + 10) ≤
        1000 * (M + 5) * (4 * M + 19) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    exact le_trans this (Asm_poly_a M)
  have hcoin : (n - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ (n : ℚ)) ≤ (M + 1000) ^ 3 := by
    have : bitSizeQ (n : ℚ) ≤ M + 1 := by
      rw [Asm_bQ_nat]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := n)); omega
    have : (n - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ (n : ℚ)) ≤
        (M + 1) * (4 * (100 * M + 1000) + 200 + 2 * (M + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact le_trans this (Asm_poly_b M)
  have := Asm_total (M + 1000) hX (s0.work) ((M + 1000) ^ 5)
    ((n - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ (n : ℚ))) ((M + 1000) ^ 15)
    (M + 201 + (M + 1000) ^ 6) ((M + 1000) ^ 10) hW0 le_rfl hcoin le_rfl (by omega) le_rfl
  have hw4' : h4.w = s4.work := rfl
  omega

theorem Asm_sample_bind {l : List ℚ} (hv : (∀ q ∈ l, 0 ≤ q) ∧ l.sum = 1) (g : ℤ → List ℚ)
    (x : List ℚ) :
    ((sampleLaw l).bind (fun t => PMF.pure (g t))) x =
      ∑ t : Fin l.length, ENNReal.ofReal ((l.get t : ℚ) : ℝ) * (if x = g t then 1 else 0) := by
  have hs : (∑ t : Fin l.length, ENNReal.ofReal ((l.get t : ℚ) : ℝ)) = 1 ∧ ∀ q ∈ l, 0 ≤ q := by
    refine ⟨?_, hv.1⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := hv.1 _ (List.get_mem l i); exact_mod_cast this)]
    have : (∑ i : Fin l.length, ((l.get i : ℚ) : ℝ)) = 1 := by
      have h1 : (∑ i : Fin l.length, l.get i) = l.sum := by
        rw [← List.sum_ofFn, List.ofFn_get]
      have : ((∑ i : Fin l.length, l.get i : ℚ) : ℝ) = 1 := by rw [h1, hv.2]; simp
      push_cast at this; exact this
    rw [this, ENNReal.ofReal_one]
  rw [sampleLaw, dif_pos hs]
  change ((PMF.map (fun t : ℤ => t) ((PMF.ofFintype _ hs.1).bind
    (fun a => PMF.pure ((a : ℕ) : ℤ)))).bind _) x = _
  have hid : PMF.map (fun t : ℤ => t) ((PMF.ofFintype _ hs.1).bind
      (fun a => PMF.pure ((a : ℕ) : ℤ))) = (PMF.ofFintype _ hs.1).bind
      (fun a => PMF.pure ((a : ℕ) : ℤ)) := PMF.map_id _
  rw [hid, PMF.bind_bind]
  simp only [PMF.pure_bind]
  rw [PMF.bind_apply, tsum_fintype]
  simp [PMF.pure_apply]

theorem Asm_law {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ)
    (hdv : ∀ ω : Split k, (∀ q ∈ distr O owner B ω, 0 ≤ q) ∧ (distr O owner B ω).sum = 1)
    (l : List ℚ) :
    (muP O owner B l).toReal =
      ∑ r : Fin n → Bool, (1 / 2 ^ n : ℝ) *
        ∑ t : Fin (distr O owner B (splitOf owner r)).length,
          (((distr O owner B (splitOf owner r)).get t : ℚ) : ℝ) *
            (if outr O owner B (splitOf owner r) (t : ℤ) = l then 1 else 0) := by
  unfold muP
  rw [PMF.bind_apply, tsum_fintype]
  simp only [Asm_sample_bind (hdv _), PMF.uniformOfFintype_apply]
  rw [ENNReal.toReal_sum (fun r _ => ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2
    (fun t _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by split_ifs <;> simp))))]
  let e : (Fin (n - 0) → Bool) ≃ (Fin n → Bool) :=
    Equiv.arrowCongr (finCongr (Nat.sub_zero n)) (Equiv.refl Bool)
  have hce : ∀ r, castR r = e r := by
    intro r; funext x; simp [castR, e, Equiv.arrowCongr, finCongr]
  refine Fintype.sum_equiv e _ _ (fun r => ?_)
  rw [hce r, ENNReal.toReal_mul, ENNReal.toReal_sum (fun t _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by split_ifs <;> simp))]
  congr 1
  · simp [Fintype.card_bool]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
      have := (hdv (splitOf owner (e r))).1 _ (List.get_mem _ t); exact_mod_cast this)]
    congr 1
    by_cases h : l = outr O owner B (splitOf owner (e r)) (t : ℤ)
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h)]; simp

theorem Asm_main :
    ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsDemandOracleFamily owner C v orc →
      ∃ xsel : Split k → Profile n k → Finset (Fin n) → ℝ,
        IsBFInExpSel owner C v (B : ℝ) (1 / 2) xsel ∧
      ∃ pay : Split k → Profile n k → Finset (Fin n) → Fin k → ℝ,
        (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).IsBFInExpectation
          owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner v (B : ℝ) c / 64 ≤
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesSplitLottery P (orc c) (mechInput owner σ B)
            (p.eval (instSize σ (mechInput owner σ B)))
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay) c := by
  refine ⟨PP, (Polynomial.X + Polynomial.C (PLc + 1000)) ^ 16, ?_⟩
  intro n k hk owner C hC v hv hxos B hB orc horc
  refine ⟨xselM owner C v B orc, mech_sel hk owner C hC v hv hxos B hB orc horc,
    payM owner C v B orc, mech_BF hk owner C hC v hv hxos B hB orc horc,
    mech_value hk owner C hC v hv hxos B hB orc horc, ?_⟩
  intro c hcC σ hrat
  have hev := Asm_chain hk owner C hC v hv B hB orc horc c hcC σ hrat
  have heval : ((Polynomial.X + Polynomial.C (PLc + 1000)) ^ 16 : Polynomial ℕ).eval
      (instSize σ (mechInput owner σ B)) = (Mof owner σ B + 1000) ^ 16 := by
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    unfold instSize Mof; congr 1
  rw [heval]
  obtain ⟨hh, hl⟩ := Ev_final hev
  refine ⟨hh, fun l => ?_⟩
  rw [hl l, Asm_law _ _ _ (fun ω => distr_valid hk owner C hC v hv B hB orc horc c hcC σ hrat ω)]
  exact law_eq hk owner C hC v hv hxos B hB orc horc c hcC σ hrat l

end P47

open MultidimBFM SantaClausNSW.MaxMin

theorem solution :
    ∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsDemandOracleFamily owner C v orc →
      ∃ xsel : Split k → Profile n k → Finset (Fin n) → ℝ,
        IsBFInExpSel owner C v (B : ℝ) (1 / 2) xsel ∧
      ∃ pay : Split k → Profile n k → Finset (Fin n) → Fin k → ℝ,
        (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).IsBFInExpectation
          owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner v (B : ℝ) c / 64 ≤
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesSplitLottery P (orc c) (mechInput owner σ B)
            (p.eval (instSize σ (mechInput owner σ B)))
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay) c :=
  P47.Asm_main
