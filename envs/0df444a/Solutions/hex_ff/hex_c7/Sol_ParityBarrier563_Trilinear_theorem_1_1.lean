-- Prove2me | solution 1 for ParityBarrier563.Trilinear.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:02:26.396921+00:00
-- url     : https://prove2.me/submissions/472daf9d-b88d-45eb-bc71-2a438cbb7d72

import Mathlib
import Definitions.hex_06.hex_13.Def_ParityBarrier563_Trilinear_Circuit
import Definitions.hex_74.hex_12.Def_ParityBarrier563_Trilinear_TrilinearFunction
import Theorems.hex_23.hex_c6.Thm_ParityBarrier563_Trilinear_lemma_2_2
import Theorems.hex_37.hex_de.Thm_ParityBarrier563_Trilinear_lemma_5_1
import Theorems.hex_1a.hex_58.Thm_ParityBarrier563_Trilinear_lemma_5_5
import Theorems.hex_9c.hex_73.Thm_ParityBarrier563_Trilinear_theorem_4_2

set_option autoImplicit false
open Filter

namespace ParityBarrier563.Trilinear.MAINAux

theorem ev_logb_le (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, Real.logb 2 x ≤ ε * x ^ α := by
  have h := (isLittleO_log_rpow_atTop hα).def (c := ε * Real.log 2) (by positivity)
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with x hx hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  calc Real.log x ≤ |Real.log x| := le_abs_self _
    _ ≤ _ := hx
    _ = _ := by ring

theorem ev_nat {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) : ∀ᶠ n : ℕ in atTop, P (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

theorem ev_const_le_logb (C : ℝ) : ∀ᶠ x : ℝ in atTop, C ≤ Real.logb 2 x :=
  (Real.tendsto_logb_atTop one_lt_two).eventually_ge_atTop C

theorem ev_const_le_rpow (C α : ℝ) (hα : 0 < α) : ∀ᶠ x : ℝ in atTop, C ≤ x ^ α :=
  (tendsto_rpow_atTop hα).eventually_ge_atTop C

theorem exists_log_le : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x →
    Real.logb 2 (8 * x + 2) ≤ x ^ ((1:ℝ)/16) := by
  have h := (ev_logb_le (1/2) (1/16) (by norm_num) (by norm_num)).and
    ((ev_const_le_rpow (2 * Real.logb 2 10) (1/16) (by norm_num)).and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨max M 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hM x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  calc Real.logb 2 (8 * x + 2) ≤ Real.logb 2 (10 * x) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    _ = Real.logb 2 10 + Real.logb 2 x := Real.logb_mul (by norm_num) hx0.ne'
    _ ≤ _ := by linarith

open ParityBarrier563.Trilinear

def subNode {n g : ℕ} (a : Fin (2 * n - 1) → Bool) : Node (TriVar n) g → Node (SliceVar n) g
  | .lit (Sum.inl v) pos => .lit v pos
  | .lit (Sum.inr l) pos => .const (if pos then a l else !(a l))
  | .const c => .const c
  | .gate j => .gate j

theorem subNode_eval {n g : ℕ} (a : Fin (2 * n - 1) → Bool) (w : SliceVar n → Bool)
    (val : Fin g → Bool) (nd : Node (TriVar n) g) :
    (subNode a nd).eval w val = nd.eval (Sum.elim w a) val := by
  cases nd with
  | lit v pos => cases v <;> cases pos <;> rfl
  | const c => rfl
  | gate j => rfl

theorem subNode_depth {n g : ℕ} (a : Fin (2 * n - 1) → Bool) (dep : Fin g → ℕ)
    (nd : Node (TriVar n) g) : (subNode a nd).depth dep = nd.depth dep := by
  cases nd with
  | lit v pos => cases v <;> rfl
  | const c => rfl
  | gate j => rfl

def subCircuit {n : ℕ} (C : Circuit (TriVar n)) (a : Fin (2 * n - 1) → Bool) :
    Circuit (SliceVar n) where
  size := C.size
  kind := C.kind
  inputs := fun i => (C.inputs i).map (subNode a)
  output := subNode a C.output

theorem sub_gateVals {n : ℕ} (C : Circuit (TriVar n)) (a : Fin (2 * n - 1) → Bool)
    (w : SliceVar n → Bool) : ∀ (i : ℕ) (h : i ≤ (subCircuit C a).size),
    (subCircuit C a).gateValsUpTo w i h = C.gateValsUpTo (Sum.elim w a) i h
  | 0, h => by funext j; exact j.elim0
  | i + 1, h => by
      have IH := sub_gateVals C a w i
      have hE : ∀ (val : Fin i → Bool) (l : List (Node (TriVar n) i)),
          (l.map (subNode a)).map (Node.eval w val) = l.map (Node.eval (Sum.elim w a) val) := by
        intro val l
        rw [List.map_map]
        exact List.map_congr_left (fun nd _ => subNode_eval a w val nd)
      simp only [Circuit.gateValsUpTo]
      simp only [IH]
      simp only [subCircuit, hE]

theorem sub_gateDepths {n : ℕ} (C : Circuit (TriVar n)) (a : Fin (2 * n - 1) → Bool) :
    ∀ (i : ℕ) (h : i ≤ (subCircuit C a).size),
    (subCircuit C a).gateDepthsUpTo i h = C.gateDepthsUpTo i h
  | 0, h => by funext j; exact j.elim0
  | i + 1, h => by
      have IH := sub_gateDepths C a i
      have hE : ∀ (dep : Fin i → ℕ) (l : List (Node (TriVar n) i)),
          (l.map (subNode a)).map (Node.depth dep) = l.map (Node.depth dep) := by
        intro dep l
        rw [List.map_map]
        exact List.map_congr_left (fun nd _ => subNode_depth a dep nd)
      simp only [Circuit.gateDepthsUpTo]
      simp only [IH]
      simp only [subCircuit, hE]

theorem sub_size {n : ℕ} (C : Circuit (TriVar n)) (a : Fin (2 * n - 1) → Bool) :
    (subCircuit C a).size = C.size := rfl

theorem sub_depth {n : ℕ} (C : Circuit (TriVar n)) (a : Fin (2 * n - 1) → Bool) :
    (subCircuit C a).depth = C.depth := by
  unfold Circuit.depth
  show Node.depth ((subCircuit C a).gateDepthsUpTo C.size le_rfl) (subNode a C.output) = _
  rw [sub_gateDepths C a C.size le_rfl]
  exact subNode_depth a _ _

theorem sub_computes {n : ℕ} (C : Circuit (TriVar n)) (a : Fin (2 * n - 1) → Bool)
    (hC : C.Computes (trilinearFn n)) : (subCircuit C a).Computes (slice n a) := by
  intro w
  have h1 : (subCircuit C a).eval w = C.eval (Sum.elim w a) := by
    unfold Circuit.eval
    show Node.eval w ((subCircuit C a).gateValsUpTo w C.size le_rfl) (subNode a C.output) = _
    rw [sub_gateVals C a w C.size le_rfl]
    exact subNode_eval a w _ _
  rw [h1, hC]
  rfl


theorem ev_all (D Γ c a₁ μ₁ μ₂ M : ℝ) (hD : 0 < D) (hc : 0 < c) (ha₁ : 0 < a₁)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ n ∧ 2 * Γ ≤ Real.logb 2 n ∧
      1 + Real.logb 2 n ≤ c * (n:ℝ) ^ (1 / D) ∧ Real.logb 2 n ≤ a₁ * c * (n:ℝ) ^ (1/D) ∧
      M ≤ μ₁ * (n:ℝ) ^ (1/D) ∧ -Real.logb 2 μ₁ ≤ Real.logb 2 n / (2 * D) ∧
      μ₂ ^ 2 * Real.logb 2 n ≤ (n:ℝ) ^ ((1:ℝ)/5) := by
  have hα : 0 < 1 / D := by positivity
  have hreal : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ∧ 2 * Γ ≤ Real.logb 2 x ∧
      1 + Real.logb 2 x ≤ c * x ^ (1 / D) ∧ Real.logb 2 x ≤ a₁ * c * x ^ (1/D) ∧
      M ≤ μ₁ * x ^ (1/D) ∧ -Real.logb 2 μ₁ ≤ Real.logb 2 x / (2 * D) ∧
      μ₂ ^ 2 * Real.logb 2 x ≤ x ^ ((1:ℝ)/5) := by
   filter_upwards [eventually_ge_atTop (2:ℝ), ev_const_le_logb (2 * Γ),
    ev_logb_le (c/2) (1/D) (by positivity) hα, ev_const_le_rpow (2/c) (1/D) hα,
    ev_logb_le (a₁ * c) (1/D) (by positivity) hα, ev_const_le_rpow (M/μ₁) (1/D) hα,
    ev_const_le_logb (-Real.logb 2 μ₁ * (2 * D)),
    ev_logb_le (1/μ₂^2) (1/5) (by positivity) (by norm_num)] with x h1 h2 h3 h4 h5 h6 h7 h8
   refine ⟨h1, h2, ?_, h5, ?_, ?_, ?_⟩
   · have : 1 ≤ c / 2 * x ^ (1/D) := by
       calc (1:ℝ) = c / 2 * (2 / c) := by field_simp
         _ ≤ _ := by gcongr
     linarith
   · calc M = μ₁ * (M / μ₁) := by field_simp
       _ ≤ _ := by gcongr
   · rw [le_div_iff₀ (by positivity)]; exact h7
   · calc μ₂ ^ 2 * Real.logb 2 x ≤ μ₂ ^ 2 * (1 / μ₂ ^ 2 * x ^ ((1:ℝ)/5)) := by gcongr
       _ = _ := by field_simp
  exact ev_nat hreal



theorem lemA (n μ₂ X L m : ℝ) (hn0 : 0 < n) (hμ₂ : 0 < μ₂) (hX0 : 0 ≤ X) (hX2 : X ^ 2 ≤ n * L)
    (h7 : μ₂ ^ 2 * L ≤ n ^ ((1:ℝ) / 5)) (hm : m ≤ μ₂ * X) : m ≤ n ^ ((3:ℝ) / 5) := by
  have hsq : (μ₂ * X) ^ 2 ≤ (n ^ ((3:ℝ) / 5)) ^ 2 := by
    have e1 : (n ^ ((3:ℝ) / 5)) ^ 2 = n * n ^ ((1:ℝ)/5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
        show (3:ℝ) / 5 * ((2:ℕ):ℝ) = 1 + 1 / 5 by norm_num, Real.rpow_add hn0, Real.rpow_one]
    rw [e1, mul_pow]
    calc μ₂ ^ 2 * X ^ 2 ≤ μ₂ ^ 2 * (n * L) := by gcongr
      _ = n * (μ₂ ^ 2 * L) := by ring
      _ ≤ _ := by gcongr
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  linarith

theorem lemB (n D L μ₁ X m : ℝ) (hn0 : 0 < n) (hD : 0 < D) (hμ₁ : 0 < μ₁) (hX0 : 0 < X)
    (hXn : n ^ (1 / D) ≤ X) (hm_lo : μ₁ * X ≤ m) (hL : L = Real.logb 2 n)
    (h6 : -Real.logb 2 μ₁ ≤ L / (2 * D)) : L / (2 * D) ≤ Real.logb 2 m := by
  have e1 : Real.logb 2 (n ^ (1 / D)) = 1 / D * L := by
    rw [hL, Real.logb_rpow_eq_mul_logb_of_pos hn0]
  have e2 : Real.logb 2 (n ^ (1 / D)) ≤ Real.logb 2 X :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hXn
  have e3 : Real.logb 2 (μ₁ * X) ≤ Real.logb 2 m :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hm_lo
  rw [Real.logb_mul hμ₁.ne' hX0.ne'] at e3
  have e4 : L / (2 * D) + L / (2 * D) = 1 / D * L := by field_simp; ring
  linarith

theorem lemC (K D Γ L b m : ℝ) (hΓ : Γ = 32768 * D * K + 1) (hD : 0 < D) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hb : b ≤ L / Γ) (hb0 : 0 ≤ b) (hlogm : L / (2 * D) ≤ Real.logb 2 m)
    (hm : 0 < m) : (2:ℝ) ^ (1024 * K * b) ≤ m ^ ((1:ℝ) / 16) := by
  have hΓ0 : 0 < Γ := by rw [hΓ]; positivity
  have hr : 32768 * D * K / Γ ≤ 1 := by rw [div_le_one hΓ0, hΓ]; linarith
  have hKb : 1024 * K * b ≤ Real.logb 2 m / 16 := by
    calc 1024 * K * b ≤ 1024 * K * (L / Γ) := by gcongr
      _ = L * (32768 * D * K / Γ) / (32 * D) := by field_simp; ring
      _ ≤ L * 1 / (32 * D) := by gcongr
      _ = (L / (2 * D)) / 16 := by field_simp; ring
      _ ≤ Real.logb 2 m / 16 := by gcongr
  calc (2:ℝ) ^ (1024 * K * b) ≤ (2:ℝ) ^ (Real.logb 2 m / 16) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hKb
    _ = m ^ ((1:ℝ) / 16) := by
        rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hm]

theorem lemD (K : ℝ) (b : ℕ) (m M' : ℝ) (hb1 : 1 ≤ b) (hm_pos : 0 < m)
    (h2bnd : (2:ℝ) ^ (1024 * K * (b:ℝ)) ≤ m ^ ((1:ℝ) / 16))
    (hM' : ∀ x : ℝ, M' ≤ x → Real.logb 2 (8 * x + 2) ≤ x ^ ((1:ℝ)/16)) (hmM' : M' ≤ m)
    (h42 : ∀ (V : Type) [Fintype V] [DecidableEq V] (b : ℕ) (κ : ℝ) (H : BoolFn V),
        1 ≤ b → 0 < κ → κ ≤ 1 → IsCNF b H →
        ∃ (m : ℕ) (S : Fin m → Finset (V → Bool)),
          (m : ℝ) ≤ (2 : ℝ) ^ (κ * Fintype.card V) ∧
          (∀ i, ∀ x ∈ S i, H x = true) ∧
          (∀ i, ((S i).card : ℝ) ≤
            (2 : ℝ) ^ (K * ((b : ℝ) * Real.logb 2 (2 / κ) / κ)) *
              Real.logb 2 (2 * Fintype.card V + 2)) ∧
          ∀ x, ind H x = ∑ i, ind (closure b (S i)) x) :
    ∀ (V : Type) [Fintype V] [DecidableEq V], (Fintype.card V : ℝ) ≤ 4 * m →
      HasClosureDecomp b V ((2 : ℝ) ^ ((Fintype.card V : ℝ) / 128)) (m ^ ((1 : ℝ) / 8)) := by
  have hlog8 : Real.logb 2 (2 / (1 / 128)) = 8 := by
    rw [show (2:ℝ) / (1 / 128) = (2:ℝ) ^ ((8:ℕ):ℝ) by rw [Real.rpow_natCast]; norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  intro V _ _ hV H hH
  obtain ⟨mm, S, h1, -, h3, h4⟩ := h42 V b (1/128) H hb1 (by norm_num) (by norm_num) hH
  refine ⟨mm, S, ?_, ?_, h4⟩
  · rw [show (Fintype.card V : ℝ) / 128 = 1 / 128 * Fintype.card V by ring]; exact h1
  · intro i
    have hc0 : (0:ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hlv : Real.logb 2 (2 * Fintype.card V + 2) ≤ m ^ ((1:ℝ) / 16) :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)).trans (hM' m hmM')
    have hlv0 : 0 ≤ Real.logb 2 (2 * Fintype.card V + 2) :=
      Real.logb_nonneg one_lt_two (by linarith)
    calc ((S i).card : ℝ)
        ≤ 2 ^ (K * (b * Real.logb 2 (2 / (1 / 128)) / (1 / 128))) *
            Real.logb 2 (2 * Fintype.card V + 2) := h3 i
      _ = 2 ^ (1024 * K * (b:ℝ)) * Real.logb 2 (2 * Fintype.card V + 2) := by
          rw [hlog8]; ring_nf
      _ ≤ m ^ ((1:ℝ) / 16) * m ^ ((1:ℝ) / 16) :=
          mul_le_mul h2bnd hlv hlv0 (by positivity)
      _ = m ^ ((1:ℝ) / 8) := by rw [← Real.rpow_add hm_pos]; norm_num

theorem lemE (d : ℕ) (hd : 3 ≤ d) (c₅ B Γ e₂ a₂ c P μ₁ X m t : ℝ) (hc₅ : 0 < c₅) (hB : 0 < B)
    (hΓ : 0 < Γ) (he₂ : 0 < e₂) (ha₂ : 0 < a₂) (hc : 0 < c) (hc1 : c ≤ 1) (hX0 : 0 < X)
    (hP : P = 512 * B * Γ * e₂ * a₂ * 2 ^ (d - 2)) (hcP : c ≤ c₅ / P)
    (hμ₁ : μ₁ = 1 / (128 * Γ * e₂ * a₂ * (2 * c) ^ (d - 2))) (hm_lo : μ₁ * X ≤ m)
    (hBt : c₅ * m ≤ B * t) (ht : t ≤ 2 * c * X) : False := by
  have k1 : c₅ * μ₁ ≤ 2 * B * c := by
    have : c₅ * μ₁ * X ≤ 2 * B * c * X := by
      calc c₅ * μ₁ * X = c₅ * (μ₁ * X) := by ring
        _ ≤ c₅ * m := by gcongr
        _ ≤ B * t := hBt
        _ ≤ B * (2 * c * X) := by gcongr
        _ = 2 * B * c * X := by ring
    exact le_of_mul_le_mul_right this hX0
  have hQ : (2 * c) ^ (d - 2) * c = 2 ^ (d - 2) * c ^ (d - 1) := by
    rw [mul_pow, mul_assoc, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
  have k2 : c₅ ≤ 256 * B * Γ * e₂ * a₂ * 2 ^ (d - 2) * c ^ (d - 1) := by
    rw [hμ₁, mul_one_div, div_le_iff₀ (by positivity)] at k1
    calc c₅ ≤ 2 * B * c * (128 * Γ * e₂ * a₂ * (2 * c) ^ (d - 2)) := k1
      _ = 256 * B * Γ * e₂ * a₂ * ((2 * c) ^ (d - 2) * c) := by ring
      _ = _ := by rw [hQ]; ring
  have hPpos : 0 < P := by rw [hP]; positivity
  have k3 : c ^ (d - 1) ≤ c₅ / P := (pow_le_of_le_one hc.le hc1 (by omega)).trans hcP
  have k4 : 256 * B * Γ * e₂ * a₂ * 2 ^ (d - 2) * c ^ (d - 1) ≤
      256 * B * Γ * e₂ * a₂ * 2 ^ (d - 2) * (c₅ / P) := by gcongr
  have k5 : 256 * B * Γ * e₂ * a₂ * 2 ^ (d - 2) * (c₅ / P) = c₅ / 2 := by
    rw [hP]; field_simp; ring
  linarith

theorem main_thm (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ C : Circuit (TriVar n), C.depth ≤ d → C.Computes (trilinearFn n) →
        (2 : ℝ) ^ (c * ((n : ℝ) * Real.logb 2 n) ^ (1 / ((d : ℝ) - 1))) ≤ C.size := by
  obtain ⟨k, q, A, hW⟩ := lemma_2_2 d hd
  obtain ⟨B, hB, h51⟩ := lemma_5_1 d hd k q A hW
  obtain ⟨hq, ⟨a₁, a₂, ha₁, ha₂, hk⟩, ⟨e₁, e₂, he₁, he₂, hqb⟩, -⟩ := hW
  obtain ⟨c₅, hc₅, M₅, hM₅, h55⟩ := lemma_5_5
  obtain ⟨K, hK, h42⟩ := theorem_4_2
  obtain ⟨M', hM'1, hM'⟩ := exists_log_le
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd
  set D : ℝ := (d : ℝ) - 1 with hD
  have hD2 : 2 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  set Γ : ℝ := 32768 * D * K + 1 with hΓ
  have hΓ0 : 0 ≤ 32768 * D * K := by positivity
  have hΓ1 : 1 ≤ Γ := by linarith
  set P : ℝ := 512 * B * Γ * e₂ * a₂ * 2 ^ (d - 2) with hP
  have hPpos : 0 < P := by positivity
  set c : ℝ := min 1 (c₅ / P) with hc
  have hcpos : 0 < c := lt_min one_pos (div_pos hc₅ hPpos)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcP : c ≤ c₅ / P := min_le_right _ _
  set μ₁ : ℝ := 1 / (128 * Γ * e₂ * a₂ * (2 * c) ^ (d - 2)) with hμ₁
  set μ₂ : ℝ := 1 / (64 * e₁ * a₁ * c ^ (d - 2)) with hμ₂
  have hμ₁pos : 0 < μ₁ := by positivity
  have hμ₂pos : 0 < μ₂ := by positivity
  have hαpos : 0 < 1 / D := by positivity
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    (ev_all D Γ c a₁ μ₁ μ₂ (max M₅ M') hDpos hcpos ha₁ hμ₁pos hμ₂pos)
  refine ⟨c, hcpos, max N0 2, le_max_right _ _, fun n hn C hCd hCf => ?_⟩
  obtain ⟨hn2, hΓL, h3, h4, h5, h6, h7⟩ := hN0 n (le_trans (le_max_left _ _) hn)
  by_contra hlt
  push Not at hlt
  set L : ℝ := Real.logb 2 n with hL
  set X : ℝ := ((n:ℝ) * L) ^ (1 / D) with hX
  set y : ℝ := (2:ℝ) ^ (c * X) with hy
  have hL1 : 1 ≤ L := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hnL : 1 ≤ (n:ℝ) * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1
  have hdD : ((d - 1 : ℕ) : ℝ) = D := by rw [Nat.cast_sub (by omega)]; simp [hD]
  have hXpow : X ^ (d - 1) = n * L := by
    rw [← Real.rpow_natCast, hdD, hX, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hDpos.ne', Real.rpow_one]
  have hXn : (n:ℝ) ^ (1 / D) ≤ X := Real.rpow_le_rpow hn0.le (le_mul_of_one_le_right hn0.le hL1) hαpos.le
  have hX1 : 1 ≤ X := Real.one_le_rpow hnL hαpos.le
  have hX0 : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ n * L := hXpow ▸ pow_le_pow_right₀ hX1 (by omega : 2 ≤ d - 1)
  set Y : ℝ := X ^ (d - 2) with hYdef
  have hY : Y * X = n * L := by
    rw [hYdef, ← pow_succ, show d - 2 + 1 = d - 1 by omega, hXpow]
  have hY0 : 0 < Y := by positivity
  have hcX1 : 1 ≤ c * X := by
    have := mul_le_mul_of_nonneg_left hXn hcpos.le
    linarith
  have h2L : (2:ℝ) ^ L = n := Real.rpow_logb (by norm_num) (by norm_num) hn0
  have hy2n : 2 * (n:ℝ) ≤ y := by
    calc 2 * (n:ℝ) = (2:ℝ) ^ (1 + L) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, h2L]
      _ ≤ y := by
          rw [hy]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have := mul_le_mul_of_nonneg_left hXn hcpos.le
          linarith
  have hy1 : 1 ≤ y := by linarith
  set s : ℕ := ⌈y⌉₊ with hsdef
  have hs_ge : y ≤ s := Nat.le_ceil y
  have hs_lt : (s:ℝ) < y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs0 : (0:ℝ) < s := by linarith
  have hs2 : 2 ≤ s := by
    have : (2:ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hsize : C.size ≤ s := by
    have : (C.size : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hVs : 2 * n ≤ s := by
    have : ((2 * n : ℕ) : ℝ) ≤ s := by push_cast; linarith
    exact_mod_cast this
  set t : ℝ := Real.logb 2 s with ht
  have ht_lo : c * X ≤ t := by
    calc c * X = Real.logb 2 y := by rw [hy, Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ t := Real.logb_le_logb_of_le one_lt_two (by positivity) hs_ge
  have ht_hi : t ≤ 2 * c * X := by
    calc t ≤ Real.logb 2 (2 * y) := Real.logb_le_logb_of_le one_lt_two hs0 (by linarith)
      _ = 1 + c * X := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two, hy,
            Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ 2 * c * X := by linarith
  have ht1 : 1 ≤ t := by linarith
  obtain ⟨hk1, hk2⟩ := hk s hs2
  obtain ⟨hq0, hq1⟩ := hq s hs2
  obtain ⟨hqb1, hqb2⟩ := hqb s hs2
  set kk : ℝ := (k s : ℝ) with hkk
  set qq : ℝ := q s with hqq
  set T : ℝ := t ^ (d - 3) with hT
  have hT0 : 0 < T := by positivity
  have hTt : T * t = t ^ (d - 2) := by
    rw [hT, ← pow_succ, show d - 3 + 1 = d - 2 by omega]
  have hkk0 : 0 < kk := lt_of_lt_of_le (mul_pos ha₁ (by linarith)) hk1
  -- b
  set b : ℕ := ⌊L / Γ⌋₊ with hbdef
  have hLΓ2 : 2 ≤ L / Γ := by rw [le_div_iff₀ (by linarith)]; linarith
  have hb_le : (b:ℝ) ≤ L / Γ := Nat.floor_le (by positivity)
  have hb_ge : L / (2 * Γ) ≤ b := by
    have := Nat.sub_one_lt_floor (L / Γ)
    have e : L / (2 * Γ) = (L / Γ) / 2 := by field_simp
    rw [e]; linarith
  have hb1 : 1 ≤ b := by
    have : (1:ℝ) ≤ b := by
      have : (1:ℝ) ≤ L / (2 * Γ) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    exact_mod_cast this
  have hLΓL : L / Γ ≤ L := div_le_self (by linarith) hΓ1
  have hbk : b ≤ k s := by
    have : (b:ℝ) ≤ kk := by
      have e1 := mul_le_mul_of_nonneg_left hXn (by positivity : 0 ≤ a₁ * c)
      have e2 := mul_le_mul_of_nonneg_left ht_lo ha₁.le
      calc (b:ℝ) ≤ L := hb_le.trans hLΓL
        _ ≤ a₁ * c * (n:ℝ) ^ (1 / D) := h4
        _ ≤ a₁ * c * X := e1
        _ = a₁ * (c * X) := by ring
        _ ≤ a₁ * t := e2
        _ ≤ kk := hk1
    exact_mod_cast (show (b:ℝ) ≤ (k s : ℝ) from this)
  set m : ℝ := qq * ((b : ℝ) / (64 * kk)) * n with hm
  have hqlo : 1 / (e₂ * T) ≤ qq := (one_div_le hq0 (by positivity)).mp hqb2
  have hqhi : qq ≤ 1 / (e₁ * T) := (le_one_div (by positivity) hq0).mp hqb1
  have hb0 : (0:ℝ) ≤ b := by positivity
  have hTt_hi : T * t ≤ (2 * c) ^ (d - 2) * Y := by
    rw [hTt, hYdef, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hTt_lo : c ^ (d - 2) * Y ≤ T * t := by
    rw [hTt, hYdef, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ht_lo _
  have hm_lo : μ₁ * X ≤ m := by
    calc μ₁ * X = (L / (2 * Γ)) * X / (64 * e₂ * a₂ * (2 * c) ^ (d - 2) * L) := by
          rw [hμ₁]; field_simp; ring
      _ ≤ b * X / (64 * e₂ * a₂ * (2 * c) ^ (d - 2) * L) := by gcongr
      _ = b * n / (64 * e₂ * a₂ * ((2 * c) ^ (d - 2) * Y)) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (64 * e₂ * a₂ * (b:ℝ) * (2 * c) ^ (d - 2)) * hY
      _ ≤ b * n / (64 * e₂ * a₂ * (T * t)) := by gcongr
      _ = (1 / (e₂ * T)) * (b / (64 * (a₂ * t))) * n := by field_simp
      _ ≤ m := by rw [hm]; gcongr
  have hm_hi : m ≤ μ₂ * X := by
    calc m ≤ (1 / (e₁ * T)) * (b / (64 * (a₁ * t))) * n := by rw [hm]; gcongr
      _ = b * n / (64 * e₁ * a₁ * (T * t)) := by field_simp
      _ ≤ b * n / (64 * e₁ * a₁ * (c ^ (d - 2) * Y)) := by gcongr
      _ = b * X / (64 * e₁ * a₁ * c ^ (d - 2) * L) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (-(64 * e₁ * a₁ * (b:ℝ) * c ^ (d - 2))) * hY
      _ ≤ L * X / (64 * e₁ * a₁ * c ^ (d - 2) * L) := by gcongr; exact hb_le.trans hLΓL
      _ = μ₂ * X := by rw [hμ₂]; field_simp
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lo
  have hμX : max M₅ M' ≤ m :=
    h5.trans ((mul_le_mul_of_nonneg_left hXn hμ₁pos.le).trans hm_lo)
  have hmM5 : M₅ ≤ m := (le_max_left _ _).trans hμX
  have hmM' : M' ≤ m := (le_max_right _ _).trans hμX
  have hm35 : m ≤ (n:ℝ) ^ ((3:ℝ) / 5) := lemA n μ₂ X L m hn0 hμ₂pos hX0.le hX2 h7 hm_hi
  have hlogm : L / (2 * D) ≤ Real.logb 2 m := lemB n D L μ₁ X m hn0 hDpos hμ₁pos hX0 hXn hm_lo hL h6
  have h2bnd : (2:ℝ) ^ (1024 * K * (b:ℝ)) ≤ m ^ ((1:ℝ) / 16) :=
    lemC K D Γ L b m hΓ hDpos hK.le (by linarith) hb_le hb0 hlogm hm_pos
  have hdec := lemD K b m M' hb1 hm_pos h2bnd hM' hmM' h42
  obtain ⟨a, ha⟩ := h55 n (k s) b (q s) m hb1 hbk hq0 hq1 rfl hmM5 hm35 hdec
  have hcard : Fintype.card (SliceVar n) = n + n := by simp [SliceVar]
  have hn2' : 2 ≤ n := by exact_mod_cast hn2
  have h51' := h51 (SliceVar n) s (slice n a) _ (subCircuit C a) (by omega) (by omega) ha
    hsize (by rw [sub_depth]; exact hCd) (sub_computes C a hCf)
  have hs_eq : (s:ℝ) ^ (-B) = (2:ℝ) ^ (t * (-B)) := by
    rw [Real.rpow_mul (by norm_num), ht, Real.rpow_logb (by norm_num) (by norm_num) hs0]
  rw [hs_eq, Real.rpow_le_rpow_left_iff one_lt_two] at h51'
  have hBt : c₅ * m ≤ B * t := by linarith
  exact lemE d hd c₅ B Γ e₂ a₂ c P μ₁ X m t hc₅ hB (by linarith) he₂ ha₂ hcpos hc1 hX0 hP hcP hμ₁ hm_lo hBt ht_hi
end ParityBarrier563.Trilinear.MAINAux

theorem solution (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ C : ParityBarrier563.Trilinear.Circuit (ParityBarrier563.Trilinear.TriVar n), C.depth ≤ d →
        C.Computes (ParityBarrier563.Trilinear.trilinearFn n) →
        (2 : ℝ) ^ (c * ((n : ℝ) * Real.logb 2 n) ^ (1 / ((d : ℝ) - 1))) ≤ C.size :=
  ParityBarrier563.Trilinear.MAINAux.main_thm d hd
