-- Prove2me | solution 1 for ShendeQSD.Synthesis.qsd_recursive_count
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T17:52:09.559848+00:00
-- url     : https://prove2.me/submissions/f16a82b6-3d87-4625-8d12-a3318f52342a

import Definitions.hex_09.hex_6c.Def_ShendeQSD_Synthesis_cnotCount
import Definitions.hex_a0.hex_3a.Def_ShendeQSD_Synthesis_muxRot
import Definitions.hex_d5.hex_1b.Def_ShendeQSD_Synthesis_rz
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry
import Theorems.hex_13.hex_d2.Thm_ShendeQSD_Synthesis_qsd
import Theorems.hex_4c.hex_06.Thm_ShendeQSD_Synthesis_muxRot_cnot_count

open scoped Kronecker Matrix
open QAlgorithms ShendeQSD.Synthesis

namespace SolQSDRec

private lemma circuit_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).unitary = c₂.unitary * c₁.unitary := by
  simp [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private lemma cnotCount_append {n : ℕ} (c₁ c₂ : Circuit gateLib n) :
    cnotCount (c₁ ++ c₂) = cnotCount c₁ + cnotCount c₂ := by
  simp [cnotCount, List.countP_append]

private noncomputable def patchBits {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k) :
    Qubits n :=
  fun a => if h : a ∈ Set.range w then u (Classical.choose h) else y a

private lemma patchBits_comp {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k) :
    patchBits w y u ∘ w = u := by
  funext b
  simp only [Function.comp_apply, patchBits]
  have hb : w b ∈ Set.range w := ⟨b, rfl⟩
  rw [dif_pos hb]
  congr 1
  exact w.injective (Classical.choose_spec hb)

private lemma patchBits_off {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k)
    {a : Fin n} (ha : a ∉ Set.range w) :
    patchBits w y u a = y a := by
  simp [patchBits, ha]

private lemma patchBits_eq_self {k n : ℕ} (w : Fin k ↪ Fin n) {y x : Qubits n}
    (h : ∀ a : Fin n, a ∉ Set.range w → y a = x a) :
    patchBits w y (x ∘ w) = x := by
  funext a
  by_cases ha : a ∈ Set.range w
  · simp only [patchBits, dif_pos ha, Function.comp_apply]
    rw [Classical.choose_spec ha]
  · simp only [patchBits, dif_neg ha]
    exact h a ha

private lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  rw [Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · simp only [embedOp, Matrix.of_apply, if_pos hyz, Matrix.mul_apply]
    have hfilter :
        ∑ x : Qubits n,
          (if ∀ a, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Qubits n => ∀ a, a ∉ Set.range w → y a = x a),
          A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxy : ∀ a, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a, a ∉ Set.range w → x a = z a := fun a ha => (hxy a ha).symm.trans (hyz a ha)
        rw [if_pos hxy, if_pos hxz, if_pos hxy]
      · rw [if_neg hxy, zero_mul, if_neg hxy]
    rw [hfilter]
    symm
    refine Finset.sum_nbij' (fun x => x ∘ w) (fun u => patchBits w y u) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha; exact (patchBits_off w y u ha).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact patchBits_eq_self w hx
    · intro u _; exact patchBits_comp w y u
    · intro x _; rfl
  · simp only [embedOp, Matrix.of_apply, if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : ∀ a, a ∉ Set.range w → y a = x a
    · have h2 : ¬ (∀ a, a ∉ Set.range w → x a = z a) :=
        fun h => hyz (fun a ha => (h1 a ha).trans (h a ha))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma embedOp_embedOp {m k n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin k) (e : Fin k ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff :
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin k, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b) := by
    constructor
    · intro h
      refine ⟨fun a ha => h a ?_, fun b hb => h (e b) ?_⟩
      · rintro ⟨c, rfl⟩; exact ha ⟨w c, rfl⟩
      · rintro ⟨c, hc⟩; exact hb ⟨c, e.injective hc⟩
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · obtain ⟨b, rfl⟩ := hae
        have hb : b ∉ Set.range w := fun ⟨c, hc⟩ => ha ⟨c, by simp [hc]⟩
        exact h2 b hb
      · exact h1 a hae
  by_cases h : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a
  · rcases hiff.mp h with ⟨h1, h2⟩
    rw [if_pos h1, if_pos h2, if_pos h]
    rfl
  · rw [if_neg h]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · have h2 : ¬ (∀ b : Fin k, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b) :=
        fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [if_pos h1, if_neg h2]
    · rw [if_neg h1]

private def mapCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    Circuit gateLib n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans e⟩

private lemma cnotCount_mapCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    cnotCount (mapCircuit e c) = cnotCount c := by
  simp [cnotCount, mapCircuit, List.countP_map, Function.comp_def]

private lemma mapCircuit_unitary {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    (mapCircuit e c).unitary = embedOp c.unitary e := by
  induction c with
  | nil => simp [mapCircuit, Circuit.unitary, embedOp_one]
  | cons g gs ih =>
      have h1 : mapCircuit e (g :: gs) =
          [⟨g.gate, g.mem, g.wires.trans e⟩] ++ mapCircuit e gs := rfl
      have h2 : g :: gs = [g] ++ gs := rfl
      rw [h1, circuit_unitary_append, ih]
      conv_rhs => rw [h2, circuit_unitary_append, embedOp_mul]
      simp [Circuit.unitary, embedOp_embedOp]

private def splitTopEquiv (m : ℕ) : Qubits (m + 1) ≃ Bool × Qubits m where
  toFun := splitTop
  invFun p := Fin.cons p.1 p.2
  left_inv y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨b, r⟩
    ext
    · rfl
    · rfl

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private lemma submatrix_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    U.submatrix e e ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : (U.submatrix e e)ᴴ = Uᴴ.submatrix e e := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [Matrix.star_eq_conjTranspose, hconj, ← submatrix_mul_equiv, hU']
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

private lemma splitTop_one_kronecker (m : ℕ) (V : Matrix (Qubits m) (Qubits m) ℂ) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ V).submatrix (splitTopEquiv m) (splitTopEquiv m) =
      embedOp V (Fin.succEmb m) := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap, embedOp, Matrix.of_apply,
    splitTopEquiv, Equiv.coe_fn_mk, splitTop, Matrix.one_apply]
  have hrange : ∀ a : Fin (m + 1), a ∉ Set.range (Fin.succEmb m) ↔ a = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [Fin.succEmb]
    · simp only [Fin.succEmb, Fin.succ_ne_zero, iff_false, not_not]
      exact ⟨j, rfl⟩
  have htail : ∀ w : Qubits (m + 1), w ∘ (Fin.succEmb m) = Fin.tail w := by
    intro w; rfl
  simp only [hrange, forall_eq, htail]
  by_cases h0 : y 0 = z 0 <;> simp [h0]

private lemma qsd_step_count (ℓ c : ℕ) (hℓ : 1 ≤ ℓ)
    (hc : ∀ V ∈ Matrix.unitaryGroup (Qubits ℓ) ℂ,
      ∃ c' : Circuit gateLib ℓ, c'.unitary = V ∧ cnotCount c' ≤ c) :
    ∀ d : ℕ, ∀ U ∈ Matrix.unitaryGroup (Qubits (ℓ + d)) ℂ,
      ∃ c' : Circuit gateLib (ℓ + d), c'.unitary = U ∧
        (cnotCount c' : ℝ) ≤
          (4 : ℝ) ^ d * ((c : ℝ) + 3 * 2 ^ (ℓ - 1)) - 3 * 2 ^ (ℓ + d - 1)
  | 0, U, hU => by
      obtain ⟨c', hu, hcnt⟩ := hc U hU
      refine ⟨c', hu, ?_⟩
      have hcntR : (cnotCount c' : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcnt
      simp only [add_zero, pow_zero, one_mul]
      linarith
  | d + 1, U, hU => by
      let m : ℕ := ℓ + d
      have hm : 1 ≤ m := by omega
      let U' : Matrix (Bool × Qubits m) (Bool × Qubits m) ℂ :=
        U.submatrix (splitTopEquiv m).symm (splitTopEquiv m).symm
      have hU' : U' ∈ Matrix.unitaryGroup (Bool × Qubits m) ℂ :=
        submatrix_mem_unitaryGroup (splitTopEquiv m).symm hU
      obtain ⟨V₁, hV₁, V₂, hV₂, V₃, hV₃, V₄, hV₄, α, β, γ, hqsd⟩ := qsd.1 U' hU'
      have hUeq :
          U = embedOp V₄ (Fin.succEmb m) * muxRotQ rz γ * embedOp V₃ (Fin.succEmb m) *
            muxRotQ ry β * embedOp V₂ (Fin.succEmb m) * muxRotQ rz α *
            embedOp V₁ (Fin.succEmb m) := by
        have hsub := congrArg (fun M => M.submatrix (splitTopEquiv m) (splitTopEquiv m)) hqsd
        have hUsub : U'.submatrix (splitTopEquiv m) (splitTopEquiv m) = U := by
          ext y z; simp [U']
        rw [hUsub] at hsub
        simp only [submatrix_mul_equiv, splitTop_one_kronecker] at hsub
        exact hsub
      obtain ⟨cv₁, huv₁, hcnt₁⟩ := qsd_step_count ℓ c hℓ hc d V₁ hV₁
      obtain ⟨cv₂, huv₂, hcnt₂⟩ := qsd_step_count ℓ c hℓ hc d V₂ hV₂
      obtain ⟨cv₃, huv₃, hcnt₃⟩ := qsd_step_count ℓ c hℓ hc d V₃ hV₃
      obtain ⟨cv₄, huv₄, hcnt₄⟩ := qsd_step_count ℓ c hℓ hc d V₄ hV₄
      obtain ⟨cα, huα, hcntα⟩ := muxRot_cnot_count rz (Or.inl rfl) m hm α
      obtain ⟨cβ, huβ, hcntβ⟩ := muxRot_cnot_count ry (Or.inr rfl) m hm β
      obtain ⟨cγ, huγ, hcntγ⟩ := muxRot_cnot_count rz (Or.inl rfl) m hm γ
      let c_tot : Circuit gateLib (m + 1) :=
        mapCircuit (Fin.succEmb m) cv₁ ++ cα ++
        mapCircuit (Fin.succEmb m) cv₂ ++ cβ ++
        mapCircuit (Fin.succEmb m) cv₃ ++ cγ ++
        mapCircuit (Fin.succEmb m) cv₄
      refine ⟨c_tot, ?_, ?_⟩
      · simp only [c_tot, circuit_unitary_append, mapCircuit_unitary,
          huv₁, huv₂, huv₃, huv₄, huα, huβ, huγ]
        rw [hUeq]
        simp only [Matrix.mul_assoc]
      · have htot_cnt :
            cnotCount c_tot =
              cnotCount cv₁ + cnotCount cα + cnotCount cv₂ + cnotCount cβ +
              cnotCount cv₃ + cnotCount cγ + cnotCount cv₄ := by
          simp only [c_tot, cnotCount_append, cnotCount_mapCircuit]
        rw [htot_cnt, hcntα, hcntβ, hcntγ]
        push_cast
        have hpow2 : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          have hm' : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm']
          rw [pow_succ, mul_comm]
        have hpow2' : (2 : ℝ) ^ (ℓ + (d + 1) - 1) = (2 : ℝ) ^ m := rfl
        rw [hpow2', pow_succ]
        dsimp only [m] at hcnt₁ hcnt₂ hcnt₃ hcnt₄ hpow2 ⊢
        linarith

end SolQSDRec

theorem solution (ℓ n c : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hc : ∀ V ∈ Matrix.unitaryGroup (Qubits ℓ) ℂ,
      ∃ c' : Circuit gateLib ℓ, c'.unitary = V ∧ cnotCount c' ≤ c) :
    ∀ U ∈ Matrix.unitaryGroup (Qubits n) ℂ, ∃ c' : Circuit gateLib n, c'.unitary = U ∧
      (cnotCount c' : ℝ) ≤ (4 : ℝ) ^ (n - ℓ) * ((c : ℝ) + 3 * 2 ^ (ℓ - 1)) - 3 * 2 ^ (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓn
  have hsub : ℓ + d - ℓ = d := Nat.add_sub_cancel_left ℓ d
  rw [hsub]
  exact SolQSDRec.qsd_step_count ℓ c hℓ hc d
