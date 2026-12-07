-- Prove2me | solution 1 for PatakiRank.Mult.theorem_2_1_part_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:13:06.041854+00:00
-- url     : https://prove2.me/submissions/4c830eeb-ba98-4532-a60a-012e4b979843

import Mathlib
import Definitions.hex_73.hex_3f.Def_BurerMonteiro_RankIncrease_SDP
import Definitions.hex_ec.hex_e2.Def_ProjLikeRetr_Spectral_SpectralSet
import Definitions.hex_c6.hex_de.Def_PatakiRank_Mult_Setting
open Matrix BurerMonteiro.RankIncrease ProjLikeRetr.Spectral

open PatakiRank
open PatakiRank.Mult

/-- Theorem 2.1, part 1 (p. 342): if `X ∈ F` for a face `F` of the feasible set of (1.1), then
`t(rank X) ≤ m + dim F`. -/
theorem solution {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i, (A i).IsSymm) (b : Fin m → ℝ) (F : Set (Matrix (Fin n) (Fin n) ℝ))
    (hF : IsFace {X | IsPrimalFeasible A b X} F) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ F) :
    ((tri X.rank : ℕ) : ℤ) ≤ (m : ℤ) + convDim F := by
      classical
      obtain ⟨hFS, hFconv, hFface⟩ := hF
      obtain ⟨hXpsd, hXb⟩ := hFS hX
      have hH : X.IsHermitian := hXpsd.1
      set d := hH.eigenvalues with hd
      have hdnn : ∀ i, 0 ≤ d i := hXpsd.eigenvalues_nonneg
      let S := {i // d i ≠ 0}
      have hrank : X.rank = Fintype.card S := hH.rank_eq_card_non_zero_eigs
      let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      have hspec : X = U * diagonal d * Uᵀ := by
        have := hH.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at this
        rw [this]
        have h1 : (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℝ) = d := by
          funext i; simp [d]
        rw [h1]
        simp [U, Matrix.star_eq_conjTranspose]
      have hUU : Uᵀ * U = 1 := by
        have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
        simpa [U, Matrix.star_eq_conjTranspose] using this
      let B : Matrix (Fin n) S ℝ := Matrix.of fun i s => U i s.1 * Real.sqrt (d s.1)
      have hXB : X = B * Bᵀ := by
        rw [hspec]
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, B, Matrix.of_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun k => d k ≠ 0)]
        have h0 : ∑ k : {k // ¬ d k ≠ 0}, U i k.1 * d k.1 * U j k.1 = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have : d k.1 = 0 := not_not.mp k.2
          simp [this]
        rw [h0, add_zero]
        apply Finset.sum_congr rfl
        intro k _
        have := Real.mul_self_sqrt (hdnn k.1)
        calc U i k.1 * d k.1 * U j k.1 = U i k.1 * (Real.sqrt (d k.1) * Real.sqrt (d k.1)) * U j k.1 := by rw [this]
          _ = _ := by ring
      have hBB : Bᵀ * B = Matrix.diagonal (fun s : S => d s.1) := by
        ext s t
        have h1 : (Uᵀ * U) s.1 t.1 = (1 : Matrix (Fin n) (Fin n) ℝ) s.1 t.1 := by rw [hUU]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, Matrix.diagonal_apply]
        have : ∑ x, U x s.1 * Real.sqrt (d s.1) * (U x t.1 * Real.sqrt (d t.1))
            = Real.sqrt (d s.1) * Real.sqrt (d t.1) * ∑ x, U x s.1 * U x t.1 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        rw [this, h1]
        by_cases hst : s = t
        · subst hst; simp [Real.mul_self_sqrt (hdnn s.1)]
        · have : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
          simp [hst, this]
      let Zf : (Sym2 S → ℝ) → Matrix S S ℝ := fun c => Matrix.of fun a b => c s(a, b)
      have hZsymm : ∀ c, (Zf c)ᵀ = Zf c := by
        intro c; ext a b; simp [Zf, Sym2.eq_swap]
      let Ylin : (Sym2 S → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        { toFun := fun c => B * Zf c * Bᵀ
          map_add' := by
            intro c c'
            have : Zf (c + c') = Zf c + Zf c' := by ext a b; rfl
            rw [this, Matrix.mul_add, Matrix.add_mul]
          map_smul' := by
            intro r c
            have : Zf (r • c) = r • Zf c := by ext a b; rfl
            rw [this, Matrix.mul_smul, Matrix.smul_mul]
            rfl }
      have hYlin : ∀ c, Ylin c = B * Zf c * Bᵀ := fun c => rfl
      have hYinj : Function.Injective Ylin := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro c hc
        rw [hYlin] at hc
        have h2 : Bᵀ * (B * Zf c * Bᵀ) * B = 0 := by rw [hc]; simp
        have h3 : Bᵀ * (B * Zf c * Bᵀ) * B
            = Matrix.diagonal (fun s : S => d s.1) * Zf c * Matrix.diagonal (fun s : S => d s.1) := by
          rw [← hBB]; simp only [Matrix.mul_assoc]
        rw [h3] at h2
        funext z
        induction z using Sym2.ind with
        | _ a b =>
          have := congrFun (congrFun h2 a) b
          simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Zf, Matrix.of_apply,
            Matrix.zero_apply] at this
          have ha := a.2
          have hb := b.2
          simp only [Pi.zero_apply]
          rcases mul_eq_zero.mp this with h | h
          · rcases mul_eq_zero.mp h with h' | h'
            · exact absurd h' ha
            · exact h'
          · exact absurd h hb
      have hquad : ∀ (Z : Matrix S S ℝ) (x : S → ℝ),
          |x ⬝ᵥ (Z *ᵥ x)| ≤ (∑ a, ∑ b, |Z a b|) * (x ⬝ᵥ x) := by
        intro Z x
        have hxx : ∀ a, x a * x a ≤ x ⬝ᵥ x := by
          intro a
          simp only [dotProduct]
          exact Finset.single_le_sum (f := fun a => x a * x a) (fun i _ => mul_self_nonneg (x i))
            (Finset.mem_univ a)
        have hab : ∀ a b, |x a * x b| ≤ x ⬝ᵥ x := by
          intro a b
          have h1 := hxx a
          have h2 := hxx b
          rw [abs_le]
          constructor
          · nlinarith [sq_nonneg (x a + x b)]
          · nlinarith [sq_nonneg (x a - x b)]
        have e : x ⬝ᵥ (Z *ᵥ x) = ∑ a, ∑ b, x a * (Z a b * x b) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [e, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro a _
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro b _
        have : |x a * (Z a b * x b)| = |Z a b| * |x a * x b| := by
          simp only [abs_mul]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (hab a b) (abs_nonneg _)
      have hpsd : ∀ (c : Sym2 S → ℝ) (t : ℝ), |t| * (∑ a, ∑ b, |Zf c a b|) ≤ 1 →
          (X + t • Ylin c).PosSemidef := by
        intro c t ht
        have e : X + t • Ylin c = B * (1 + t • Zf c) * Bᴴ := by
          rw [hXB, hYlin, conjTranspose_eq_transpose_of_trivial]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [e]
        apply PosSemidef.mul_mul_conjTranspose_same
        apply PosSemidef.of_dotProduct_mulVec_nonneg
        · unfold Matrix.IsHermitian
          rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_smul,
            Matrix.transpose_one, hZsymm]
        · intro x
          rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul]
          have hq := hquad (Zf c) x
          have hxx : 0 ≤ x ⬝ᵥ x := by
            simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
          have h1 : -(|t| * |x ⬝ᵥ (Zf c *ᵥ x)|) ≤ t * (x ⬝ᵥ (Zf c *ᵥ x)) := by
            rw [← abs_mul]; exact neg_abs_le _
          have h2 : |t| * |x ⬝ᵥ (Zf c *ᵥ x)| ≤ |t| * ((∑ a, ∑ b, |Zf c a b|) * (x ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left hq (abs_nonneg t)
          have h3 : |t| * ((∑ a, ∑ b, |Zf c a b|) * (x ⬝ᵥ x)) ≤ x ⬝ᵥ x := by
            rw [← mul_assoc]
            calc |t| * (∑ a, ∑ b, |Zf c a b|) * (x ⬝ᵥ x) ≤ 1 * (x ⬝ᵥ x) :=
                  mul_le_mul_of_nonneg_right ht hxx
              _ = _ := one_mul _
          linarith
      have hfadd : ∀ i (M N : Matrix (Fin n) (Fin n) ℝ), frob (A i) (M + N) = frob (A i) M + frob (A i) N := by
        intro i M N; simp only [frob, Matrix.mul_add, Matrix.trace_add]
      have hfsmul : ∀ i (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ), frob (A i) (r • M) = r * frob (A i) M := by
        intro i r M; simp only [frob, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      let Φ : (Sym2 S → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun c i => frob (A i) (Ylin c)
          map_add' := by intro c c'; funext i; simp only [map_add, hfadd, Pi.add_apply]
          map_smul' := by intro r c; funext i; simp only [map_smul, hfsmul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
      have hΦ : ∀ c i, Φ c i = frob (A i) (Ylin c) := fun c i => rfl
      have hdim : (Fintype.card (Sym2 S) : ℤ) ≤ m + Module.finrank ℝ (LinearMap.ker Φ) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker Φ
        have h2 := Submodule.finrank_le (LinearMap.range Φ)
        rw [Module.finrank_fintype_fun_eq_card] at h1 h2
        simp only [Fintype.card_fin] at h2
        omega
      set k := Module.finrank ℝ (LinearMap.ker Φ) with hk
      let bK := Module.finBasis ℝ (LinearMap.ker Φ)
      let Kc : Fin k → ℝ := fun l => ∑ a, ∑ b, |Zf (bK l : Sym2 S → ℝ) a b|
      have hKc : ∀ l, 0 ≤ Kc l := fun l => Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg _))
      let ε : Fin k → ℝ := fun l => 1 / (Kc l + 1)
      have hεpos : ∀ l, 0 < ε l := fun l => by have := hKc l; positivity
      have hεb : ∀ l, |ε l| * Kc l ≤ 1 := by
        intro l
        have := hKc l
        rw [abs_of_pos (hεpos l)]
        show 1 / (Kc l + 1) * Kc l ≤ 1
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
        linarith
      let Yv : Fin k → Matrix (Fin n) (Fin n) ℝ := fun l => Ylin (bK l : Sym2 S → ℝ)
      have hYv0 : ∀ l i, frob (A i) (Yv l) = 0 := by
        intro l i
        have := (bK l).2
        rw [LinearMap.mem_ker] at this
        have := congrFun this i
        rw [hΦ] at this
        exact this
      have hmem : ∀ l, X + ε l • Yv l ∈ F := by
        intro l
        have hp := hpsd (bK l) (ε l) (hεb l)
        have hm := hpsd (bK l) (-(ε l)) (by rw [abs_neg]; exact hεb l)
        have hfe : ∀ t : ℝ, ∀ i, frob (A i) (X + t • Yv l) = b i := by
          intro t i; rw [hfadd, hfsmul, hYv0, hXb]; ring
        have eq : X = (1 / 2 : ℝ) • ((X + ε l • Yv l) + (X + (-(ε l)) • Yv l)) := by
          ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
        exact (hFface X hX _ ⟨hp, hfe _⟩ _ ⟨hm, hfe _⟩ eq).1
      have hli0 : LinearIndependent ℝ Yv := by
        have := bK.linearIndependent.map' (Ylin ∘ₗ (LinearMap.ker Φ).subtype)
          (LinearMap.ker_eq_bot.mpr (hYinj.comp Subtype.val_injective))
        exact this
      have hli : LinearIndependent ℝ (fun l => ε l • Yv l) := by
        have := hli0.units_smul (fun l => Units.mk0 (ε l) (hεpos l).ne')
        convert this using 1
        funext l
        simp [Pi.smul_apply, Units.smul_def]
      let v : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ := Fin.cons X (fun l => X + ε l • Yv l)
      have hvF : ∀ i, v i ∈ F := by
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · simpa [v] using hX
        · simpa [v] using hmem l
      have hvai : AffineIndependent ℝ v := by
        rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
        let e : {x : Fin (k + 1) // x ≠ 0} → Fin k := fun i => i.1.pred i.2
        have he : Function.Injective e := by
          rintro ⟨i, hi⟩ ⟨j, hj⟩ h
          exact Subtype.ext ((Fin.pred_inj).mp h)
        have : (fun i : {x : Fin (k + 1) // x ≠ 0} => v i -ᵥ v 0) = (fun l => ε l • Yv l) ∘ e := by
          funext ⟨i, hi⟩
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
          simp [v, e]
        rw [this]
        exact hli.comp e he
      have hbdd : BddAbove {p : ℕ | ∃ v : Fin p → Matrix (Fin n) (Fin n) ℝ, (∀ i, v i ∈ F) ∧
          AffineIndependent ℝ v} := by
        refine ⟨Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) + 1, ?_⟩
        rintro p ⟨w, _, hw⟩
        have h1 := hw.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range w))
        simp only [Fintype.card_fin] at h1
        omega
      have hle : k + 1 ≤ sSup {p : ℕ | ∃ v : Fin p → Matrix (Fin n) (Fin n) ℝ, (∀ i, v i ∈ F) ∧
          AffineIndependent ℝ v} := le_csSup hbdd ⟨v, hvF, hvai⟩
      have htri : tri X.rank = Fintype.card (Sym2 S) := by
        rw [hrank, Sym2.card, Nat.choose_two_right]
        unfold tri
        rw [Nat.add_sub_cancel, Nat.mul_comm]
      unfold convDim
      rw [htri]
      omega
