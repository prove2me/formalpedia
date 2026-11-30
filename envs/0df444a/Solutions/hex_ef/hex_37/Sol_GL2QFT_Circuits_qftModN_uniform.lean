-- Prove2me | solution 1 for GL2QFT.Circuits.qftModN_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T03:14:54.277223+00:00
-- url     : https://prove2.me/submissions/b47e5973-0166-4924-8e3f-8bd869a34a12
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Mathlib.Analysis.Fourier.ZMod
import Theorems.hex_48.hex_d5.Thm_GL2QFT_Circuits_qftModN_prepN_uniform
import Theorems.hex_fc.hex_8b.Thm_GL2QFT_Circuits_qftModN_phaseMul_uniform
import Theorems.hex_81.hex_87.Thm_GL2QFT_Circuits_qftModN_shiftFrequencySubtract_uniform
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
-- Apache-2.0. See the attribution at the norm lemma.

set_option autoImplicit false
noncomputable section
open Classical
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace CyclicClean

variable {n : ℕ} [NeZero n]

def unif (n : ℕ) : Matrix (ZMod n × ZMod n) (ZMod n) ℂ :=
  Matrix.of fun p a => if p.1 = a then FieldData.isqrt n else 0

def phase (n : ℕ) : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℂ :=
  Matrix.of fun p' p => if p' = p then
    Complex.exp (2 * Real.pi * Complex.I * ((p.1.val * p.2.val : ℕ) : ℂ) / (n : ℂ)) else 0

def copied (n : ℕ) : Matrix (ZMod n × ZMod n) (ZMod n) ℂ :=
  Matrix.of fun p a => if p.1 = a then qftModMat n p.2 a else 0

def erase (n : ℕ) : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℂ :=
  Matrix.of fun p' p => qftModMat n p'.1 (p.1-p'.2) * star (qftModMat n p.2 (p.1-p'.2))

lemma chi (x y : ZMod n) :
    qftModMat n y x = FieldData.isqrt n * ZMod.stdAddChar (x*y) := by
  have h := ZMod.toCircle_natCast (N := n) (x.val*y.val)
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at h
  simpa only [qftModMat, Matrix.of_apply, Nat.cast_mul, ZMod.stdAddChar_apply, h]

lemma chi_star (t : ZMod n) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change star ((ZMod.toCircle t : Circle) : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

lemma scale (n : ℕ) [NeZero n] :
    (FieldData.isqrt n * FieldData.isqrt n) * (n : ℂ) = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := Real.sq_sqrt hn.le
  have hsp := Real.sqrt_pos.2 hn
  simp only [FieldData.isqrt]
  norm_cast
  field_simp
  nlinarith

lemma scale_star (n : ℕ) : star (FieldData.isqrt n) = FieldData.isqrt n := by
  simp [FieldData.isqrt, RCLike.star_def]

lemma orthogonal (a x : ZMod n) :
    ∑ z, star (qftModMat n z a) * qftModMat n z x = if a = x then 1 else 0 := by
  have hs (t : ZMod n) : ∑ z, ZMod.stdAddChar (t*z) = if t=0 then (n:ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
  have term (z : ZMod n) : star (qftModMat n z a) * qftModMat n z x =
      (FieldData.isqrt n * FieldData.isqrt n) * ZMod.stdAddChar ((x-a)*z) := by
    rw [chi, chi, star_mul, chi_star, scale_star, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, hs]
  by_cases h : a=x
  · subst x; simpa using scale n
  · simp [sub_ne_zero.mpr (Ne.symm h), h]

lemma phase_unif (n : ℕ) [NeZero n] : phase n * unif n = copied n := by
  ext ⟨b,z⟩ a
  rw [Matrix.mul_apply, Finset.sum_eq_single (b,z)]
  · by_cases h : b=a <;> simp [phase,unif,copied,qftModMat,h,mul_comm]
  · intro j _ h
    simp [phase, Ne.symm h]
  · simp

lemma erase_copied (a y b : ZMod n) :
    (erase n * copied n) (y,b) a = if b=0 then qftModMat n y a else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [erase, copied, Matrix.of_apply, if_true, mul_assoc, ← Finset.mul_sum, orthogonal]
    by_cases h : b=0
    · simp [h]
    · have hd : a-b ≠ a := by simpa using h
      simp [h,hd]
  · intro z _ h
    simp [copied,h]
  · simp

lemma supported_iso (f : ZMod n → ZMod n → ℂ) (hf : ∀ a, ∑ z, star (f z a)*f z a = 1) :
    let M : Matrix (ZMod n × ZMod n) (ZMod n) ℂ := Matrix.of fun p a => if p.1=a then f p.2 a else 0
    M.conjTranspose * M = 1 := by
  dsimp only
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a=b
    · subst b; simpa using hf a
    · simp [h]
  · intro c _ hc
    simp [hc]
  · simp

lemma unif_iso (n : ℕ) [NeZero n] : (unif n).conjTranspose * unif n = 1 := by
  apply supported_iso (fun _ _ => FieldData.isqrt n)
  intro a
  simpa [scale_star, mul_comm] using scale n

lemma copied_iso (n : ℕ) [NeZero n] : (copied n).conjTranspose * copied n = 1 := by
  apply supported_iso fun z a => qftModMat n z a
  intro a
  simpa using orthogonal a a

end CyclicClean
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace CyclicClean

lemma code_injective {n w : ℕ} [NeZero n] (hn : n ≤ 2^w) :
    Function.Injective (zmodCode w n) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<w
  · exact congrFun h ⟨k,hk⟩
  · have hb : 2^w ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le (hn.trans hb)),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le (hn.trans hb))]

lemma pad_trailing {w : ℕ} (l m : ℕ) (s : Qubits w) :
    padTo m (Fin.append s (fun _ : Fin l => false)) = padTo m s := by
  funext i
  unfold padTo
  by_cases h : i.val < w
  · have he : i.val < w+l := by omega
    simp only [dif_pos h, dif_pos he]
    exact Fin.append_left s (fun _ : Fin l => false) ⟨i.val,h⟩
  · rw [dif_neg h]
    split_ifs with hb
    · let t : Fin l := ⟨i.val-w,by omega⟩
      have hidx : (⟨i.val,hb⟩ : Fin (w+l)) = Fin.natAdd w t := by
        apply Fin.ext
        change i.val = w + (i.val-w)
        omega
      rw [hidx, Fin.append_right]
    · rfl

-- Dropping known zero suffixes preserves the same circuit, printer and gate bound.
lemma drop_zero_suffix {P : FieldData → Prop} {X Y : FieldData → Type}
    [∀ D, Fintype (X D)] [∀ D, Fintype (Y D)] {u v : FieldData → ℕ}
    (ci : ∀ D, X D → Qubits (u D)) (co : ∀ D, Y D → Qubits (v D))
    (s t : FieldData → ℕ) {M : ∀ D, Matrix (Y D) (X D) ℂ}
    (h : UniformlyImplementsOn P (fun D x => Fin.append (ci D x) (fun _ : Fin (s D) => false))
      (fun D y => Fin.append (co D y) (fun _ : Fin (t D) => false)) M) :
    UniformlyImplementsOn P ci co M := by
  obtain ⟨wires,circ,f,c,hf,hp,hs,hu⟩ := h
  refine ⟨wires,circ,f,c,hf,hp,hs,?_⟩
  intro D hD k
  obtain ⟨hi,ho,him⟩ := hu D hD k
  dsimp only at hi ho
  exact ⟨by omega,by omega,by simpa only [pad_trailing] using him⟩

end CyclicClean
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace CyclicClean

-- Gram-to-norm argument adapted from dmitry's verified Mackey encoder work on Prove2Me.
private theorem norm_action_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) (h : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]

theorem synthesis {P : FieldData → Prop} (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D ≤ 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2)^c) :
    UniformlyImplementsOn P (fun D => zmodCode (W D) (N D)) (fun D => zmodCode (W D) (N D))
      (fun D => qftModMat (N D)) := by
  let code := fun D => zmodCode (W D) (N D)
  let both := fun D => appendCode (code D) (code D)
  let start := fun D (x : ZMod (N D)) => Fin.append (code D x) (fun _ : Fin 0 => false)
  have prep := qftModN_prepN_uniform N W hN hfN hfW hWbnd
  have framed := uniformlyImplementsOn_frame code prep (fun D hD => code_injective (hN D hD).2) hfW
  have pre : UniformlyImplementsOn P start both (fun D => unif (N D)) := by
    have r := uniformlyImplementsOn_restrict
      (fun D (x : ZMod (N D)) => (x, ())) (fun D (p : ZMod (N D) × ZMod (N D)) => p) framed
      (fun _ _ _ _ h => congrArg Prod.fst h) (fun _ _ => Function.injective_id)
      (by intro _ _ _ p h; exact (h p rfl).elim)
    exact r
  have phases : UniformlyImplementsOn P both both (fun D => phase (N D)) :=
    qftModN_phaseMul_uniform N W hN hfN hfW hWbnd
  have copyImpl : UniformlyImplementsOn P start both (fun D => copied (N D)) :=
    uniformlyImplementsOn_eq
      (uniformlyImplementsOn_seq pre phases (fun D _ => norm_action_of_iso _ (unif_iso (N D))))
      (fun D _ => phase_unif (N D))
  have eraseImpl : UniformlyImplementsOn P both both (fun D => erase (N D)) :=
    qftModN_shiftFrequencySubtract_uniform N W hN hfN hfW hWbnd
  have clean := uniformlyImplementsOn_seq copyImpl eraseImpl (fun D _ => norm_action_of_iso _ (copied_iso (N D)))
  have final := uniformlyImplementsOn_restrict (fun D (x : ZMod (N D)) => x)
    (fun D (y : ZMod (N D)) => (y,0)) clean (fun _ _ => Function.injective_id)
    (fun _ _ _ _ h => congrArg Prod.fst h) (by
      intro D _ x p h
      obtain ⟨y,b⟩ := p
      have hb : b ≠ 0 := fun e => h y (by simp [e])
      simpa only [erase_copied, if_neg hb])
  have res : UniformlyImplementsOn P start (fun D y => both D (y,0)) (fun D => qftModMat (N D)) := by
    apply uniformlyImplementsOn_eq final
    intro D _
    ext y x
    simpa only [Matrix.submatrix_apply, erase_copied, if_true]
  apply drop_zero_suffix code code (fun _ => 0) W
  have zeroWord (D : FieldData) : code D 0 = (fun _ => false) := by
    funext i
    simp [code,zmodCode]
  simpa only [start,both,appendCode,zeroWord] using res

end CyclicClean
theorem solution {P : FieldData → Prop} (N W : FieldData → ℕ) [∀ D, NeZero (N D)] (hN : ∀ D, P D → 1 ≤ N D ∧ N D ≤ 2 ^ W D) (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D)) (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D)) (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c) : UniformlyImplementsOn P (fun D => zmodCode (W D) (N D)) (fun D => zmodCode (W D) (N D)) (fun D => qftModMat (N D)) := CyclicClean.synthesis N W hN hfN hfW hWbnd
