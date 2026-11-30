-- Prove2me | solution 1 for GL2QFT.Circuits.lemma_6_8_log_g
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T02:32:21.837595+00:00
-- url     : https://prove2.me/submissions/af564510-7439-4e7d-98e8-394166daebee
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Theorems.hex_18.hex_09.Thm_GL2QFT_Circuits_shorDlog_of_powMul
import Theorems.hex_c5.hex_4a.Thm_GL2QFT_Circuits_fq_powMul_and_exp_uniform
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_bb.hex_31.Thm_GL2QFT_Circuits_uniformlyImplementsOn_sum
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_05.hex_4a.Thm_GL2QFT_Circuits_fieldWidths_poly
import Theorems.hex_2c.hex_fa.Thm_GL2QFT_Circuits_qMinusOne_encBin_poly
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

noncomputable section
open Classical QAlgorithms
namespace GL2QFT.Circuits.FieldLog
def scalarCode (D : FieldData) (x : D.Fq) := D.tagCode (.inl x)
def unitCode (D : FieldData) (x : D.Fqˣ) := scalarCode D x.val
def exponentCode (D : FieldData) := zmodCode D.labW (D.q-1)
def emptyCode (_ : FieldData) (_ : Unit) : Qubits 0 := fun _ => false

def splitInput (D : FieldData) (a : D.Fq) : Unit ⊕ D.Fqˣ :=
  if h : a=0 then .inl () else .inr (Units.mk0 a h)
def splitOutput (D : FieldData) : Option D.Lab → Unit ⊕ D.Lab
  | none => .inl () | some d => .inr d
def routedInputCode (D : FieldData) (a : D.Fq) :=
  sumCode (emptyCode D) (unitCode D) (splitInput D a)
def clearedExponentCode (D : FieldData) (d : D.Lab) :=
  appendCode (scalarCode D) (exponentCode D) (0,d)
def routedOutputCode (D : FieldData) (c : Option D.Lab) :=
  sumCode (emptyCode D) (clearedExponentCode D) (splitOutput D c)
end GL2QFT.Circuits.FieldLog

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.FieldLog QAlgorithms QAlgorithms.Complexity
open GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
open OAI.MetricKMedian.Binary QAlgorithms.LocalHamiltonian
namespace FieldLogAssembly
-- Finite-field exponent and injectivity lemmas adapted from dmitry’s Apache-2.0
-- Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f.
lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [ZMod.card, hdim] at hc
  exact hc

lemma card_Fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  have hdim : Module.finrank D.Fq D.Fq2 = 2 := by
    rw [(AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]
  have hc := Module.card_eq_pow_finrank (K := D.Fq) (V := D.Fq2)
  rw [card_Fq, hdim] at hc
  exact hc

lemma card_Fq_units (D : FieldData) : Fintype.card D.Fqˣ = D.q - 1 := by
  rw [Fintype.card_units, card_Fq]

lemma algebraMap_gen (D : FieldData) : algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  unfold FieldData.gen
  have hnorm := @FiniteField.algebraMap_norm_eq_pow D.Fq D.Fq2 _ _ _ _ D.h
  rw [hnorm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_Fq2, card_Fq]
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
    have hq2 : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by omega)
    zify [Nat.le_of_lt hq, hq2]
    ring
  rw [hsq, Nat.mul_div_cancel _ (by omega)]

lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  let f : D.Fq →* D.Fq2 := (algebraMap D.Fq D.Fq2).toMonoidHom
  have hf : Function.Injective f := (algebraMap D.Fq D.Fq2).injective
  rw [← orderOf_injective f hf D.gen]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / ((D.q ^ 2 - 1).gcd (D.q + 1)) = D.q - 1
  have hq : 1 < D.q := D.one_lt_q
  have hsq : D.q ^ 2 - 1 = (D.q - 1) * (D.q + 1) := by
    have hq2 : 1 ≤ D.q ^ 2 := Nat.one_le_pow 2 D.q (by omega)
    zify [Nat.le_of_lt hq, hq2]
    ring
  rw [hsq, Nat.gcd_eq_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega)]

lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro h
  have ho := orderOf_gen D
  rw [h, orderOf_zero] at ho
  have := D.one_lt_q
  omega

def uGen (D : FieldData) : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)

lemma orderOf_uGen (D : FieldData) : orderOf (uGen D) = D.q - 1 := by
  rw [← orderOf_injective (Units.coeHom D.Fq) Units.val_injective (uGen D)]
  exact orderOf_gen D

lemma exists_pow_gen (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : ∃ n : ℕ, D.gen ^ n = x := by
  let u := uGen D
  let φ : Fin (D.q - 1) → D.Fqˣ := fun k => u ^ k.val
  have hinj : Function.Injective φ := by
    intro i j hij
    have heq : u ^ i.val = u ^ j.val := hij
    rw [pow_eq_pow_iff_modEq, orderOf_uGen] at heq
    change i.val % (D.q - 1) = j.val % (D.q - 1) at heq
    ext
    rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at heq
  have hcard : Fintype.card (Fin (D.q - 1)) = Fintype.card D.Fqˣ := by
    rw [Fintype.card_fin, card_Fq_units]
  have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  obtain ⟨k, hk⟩ := hbij.2 (Units.mk0 x hx)
  exact ⟨k.val, by simpa [φ, u, uGen] using congrArg Units.val hk⟩

lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.gen ^ D.dlog x = x := by
  unfold FieldData.dlog
  rw [dif_pos (exists_pow_gen D hx)]
  exact Nat.find_spec (exists_pow_gen D hx)

lemma gen_pow_dlogLab (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    D.gen ^ (D.dlogLab x).val = x := by
  have : NeZero (D.q - 1) := ⟨by have := D.one_lt_q; omega⟩
  have hval : (D.dlogLab x).val = D.dlog x % (D.q - 1) := by
    change ZMod.val (Nat.cast (D.dlog x) : ZMod (D.q - 1)) = _
    rw [ZMod.val_natCast]
  rw [hval, ← orderOf_gen D, pow_mod_orderOf]
  exact gen_pow_dlog D hx

lemma eq_dlogLab_of_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) {d : D.Lab}
    (hd : D.gen ^ d.val = x) : d = D.dlogLab x := by
  have : NeZero (D.q - 1) := ⟨by have := D.one_lt_q; omega⟩
  have heq : D.gen ^ d.val = D.gen ^ (D.dlogLab x).val := hd.trans (gen_pow_dlogLab D hx).symm
  have hmod : d.val ≡ (D.dlogLab x).val [MOD orderOf D.gen] := by
    have h1 : (uGen D) ^ d.val = (uGen D) ^ (D.dlogLab x).val := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val, uGen] using heq
    rw [pow_eq_pow_iff_modEq, orderOf_uGen] at h1
    rwa [orderOf_gen]
  rw [orderOf_gen] at hmod
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt hmod (ZMod.val_lt d) (ZMod.val_lt _))

lemma dlogLab_units_injective (D : FieldData) :
    Function.Injective (fun u : D.Fqˣ => D.dlogLab (u : D.Fq)) := by
  intro u v h
  dsimp only at h
  apply Units.ext
  have hu := gen_pow_dlogLab D u.ne_zero
  have hv := gen_pow_dlogLab D v.ne_zero
  rw [h] at hu
  exact hu.symm.trans hv

lemma permMat_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) :
    (permMat f).conjTranspose * permMat f = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f x₁)]
  · by_cases h : x₁ = x₂
    · subst h; simp
    · simp [h]; exact hf.ne h
  · intro y _ hy
    simp [hy]
  · intro hmem; exact absurd (Finset.mem_univ (f x₁)) hmem

lemma tagCode_inl_bit (D : FieldData) (x : D.Fq) (k : ℕ) (hk : k < (D.r + 1) * D.labW) :
    D.tagCode (.inl x) ⟨k, hk⟩ =
      (if k < D.labW then false else (D.digit x (k / D.labW - 1)).testBit (k % D.labW)) := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hL : 0 < D.labW := by
    have : 4 ≤ D.q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
    exact Nat.clog_pos (by decide) (by omega)
  dsimp only [FieldData.tagCode, packNat]
  by_cases h1 : k < D.labW
  · have hdiv0 : k / D.labW = 0 := Nat.div_eq_of_lt h1
    simp [h1, hdiv0]
  · have hdiv_pos : 1 ≤ k / D.labW := Nat.div_pos (not_lt.mp h1) hL
    have hdiv_ne : k / D.labW ≠ 0 := by omega
    simp [h1, hdiv_pos, hdiv_ne]

def polyEvalFq (D : FieldData) (v : ℕ → ℕ) : D.Fq :=
  ∑ j ∈ Finset.range D.r, ((v j : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ j

lemma polyEvalFq_congr (D : FieldData) {u v : ℕ → ℕ} (h : ∀ j < D.r, u j = v j) :
    polyEvalFq D u = polyEvalFq D v := by
  unfold polyEvalFq
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

lemma polyEvalFq_digits (D : FieldData) (x : D.Fq) :
    polyEvalFq D (fun j => D.digit x j) = x := by
  let P := AdjoinRoot.modByMonicHom D.f_monic x
  have hmk : AdjoinRoot.mk D.f P = x := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have hdiv := congrArg (AdjoinRoot.mk D.f) (Polynomial.modByMonic_add_div q D.f)
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hdiv
      simpa [P, AdjoinRoot.modByMonicHom_mk D.f_monic q] using hdiv
  have hP_deg : P = ∑ j ∈ Finset.range D.r, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    by_cases h0 : P = 0
    · simp [h0]
    · have hdeg_lt : P.degree < D.f.degree := by
        induction x using AdjoinRoot.induction_on with
        | ih q =>
          dsimp only [P]
          rw [AdjoinRoot.modByMonicHom_mk D.f_monic q]
          exact Polynomial.degree_modByMonic_lt q D.f_monic
      have hlt : P.natDegree < D.r := by
        rw [← D.f_deg]
        exact Polynomial.natDegree_lt_natDegree h0 hdeg_lt
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P D.r hlt
  have hev := congrArg (AdjoinRoot.mk D.f) hP_deg
  rw [hmk, map_sum] at hev
  have hdigit : ∀ j, ((D.digit x j : ℕ) : D.Fq) = AdjoinRoot.of D.f (P.coeff j) := fun j => by
    dsimp only [FieldData.digit, P]
    rw [← map_natCast (AdjoinRoot.of D.f), ZMod.natCast_zmod_val]
  unfold polyEvalFq
  conv_rhs => rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hdigit]

lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

lemma digit_lt_p (D : FieldData) (x : D.Fq) (j : ℕ) : D.digit x j < D.p :=
  ZMod.val_lt _

lemma digit_testBit_of_ge (D : FieldData) (x : D.Fq) (j i : ℕ) (hi : D.digitW ≤ i) :
    (D.digit x j).testBit i = false := by
  have hlt : D.digit x j < 2 ^ D.digitW :=
    lt_of_lt_of_le (digit_lt_p D x j) (Nat.le_pow_clog (by decide : 1 < 2) D.p)
  have hlt_i : D.digit x j < 2 ^ i :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_eq_false_of_lt hlt_i

lemma tagCode_inl_injective (D : FieldData) : Function.Injective (fun a : D.Fq => D.tagCode (.inl a)) := by
  intro a₁ a₂ h
  have hd : ∀ j < D.r, D.digit a₁ j = D.digit a₂ j := fun j hj => by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < D.digitW
    · have hk : (j + 1) * D.labW + i < (D.r + 1) * D.labW := by
        have h1 : i < D.labW := lt_of_lt_of_le hi (digitW_le_labW D)
        calc (j + 1) * D.labW + i < (j + 1) * D.labW + D.labW := by omega
          _ = (j + 2) * D.labW := by ring
          _ ≤ (D.r + 1) * D.labW := Nat.mul_le_mul_right _ (by omega)
      have hbit := congrArg (fun f : Qubits ((D.r + 1) * D.labW) => f ⟨(j + 1) * D.labW + i, hk⟩) h
      dsimp only at hbit
      rw [tagCode_inl_bit D a₁ _ hk, tagCode_inl_bit D a₂ _ hk] at hbit
      have hlab0 : 0 < D.labW := Nat.le_trans (digitW_pos D) (digitW_le_labW D)
      have hge : ¬ ((j + 1) * D.labW + i < D.labW) := by
        have : D.labW ≤ (j + 1) * D.labW := Nat.le_mul_of_pos_left _ (by omega); omega
      have hdiv : ((j + 1) * D.labW + i) / D.labW - 1 = j := by
        rw [add_comm ((j + 1) * D.labW) i, Nat.add_mul_div_right _ _ hlab0, Nat.div_eq_of_lt (lt_of_lt_of_le hi (digitW_le_labW D))]; omega
      have hmod : ((j + 1) * D.labW + i) % D.labW = i := by
        rw [add_comm ((j + 1) * D.labW) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hi (digitW_le_labW D))]
      simpa [hge, hdiv, hmod] using hbit
    · rw [digit_testBit_of_ge D a₁ j i (not_lt.mp hi), digit_testBit_of_ge D a₂ j i (not_lt.mp hi)]
  rw [← polyEvalFq_digits D a₁, ← polyEvalFq_digits D a₂]
  exact polyEvalFq_congr D hd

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


private theorem restrict_perm {P : FieldData → Prop} {X Y A B : FieldData → Type}
    [∀ D, Fintype (X D)] [∀ D, Fintype (Y D)] [∀ D, Fintype (A D)] [∀ D, Fintype (B D)]
    [∀ D, DecidableEq (Y D)] [∀ D, DecidableEq (B D)] {w v : FieldData → ℕ}
    {ci : ∀ D, X D → Qubits (w D)} {co : ∀ D, Y D → Qubits (v D)}
    {f : ∀ D, X D → Y D} (h : UniformlyImplementsOn P ci co (fun D => permMat (f D)))
    (ix : ∀ D, A D → X D) (iy : ∀ D, B D → Y D) (g : ∀ D, A D → B D)
    (hx : ∀ D, Function.Injective (ix D)) (hy : ∀ D, Function.Injective (iy D))
    (he : ∀ D a, f D (ix D a) = iy D (g D a)) :
    UniformlyImplementsOn P (fun D a => ci D (ix D a)) (fun D b => co D (iy D b))
      (fun D => permMat (g D)) := by
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_restrict ix iy h (fun D _ => hx D)
    (fun D _ => hy D) (by
      intro D _ a y hole
      simp [permMat,he,Ne.symm (hole (g D a))]))
  intro D _
  ext b a
  simp [Matrix.submatrix_apply,permMat,he,(hy D).eq_iff]

private abbrev U (D : FieldData) := D.Fqˣ
private abbrev R (D : FieldData) := D.Lab
private def logU (D : FieldData) (u : U D) := D.dlogLab (u : D.Fq)
private def powU (D : FieldData) (d : R D) : U D := uGen D ^ d.val
private theorem val_powU (D : FieldData) (d : R D) : (powU D d).val = D.gen^d.val := by
  simp [powU,Units.val_pow_eq_pow_val,uGen]

private theorem powU_logU (D : FieldData) (u : U D) : powU D (logU D u) = u := by
  apply Units.ext
  exact (val_powU ..).trans (gen_pow_dlogLab D u.ne_zero)

private theorem logU_powU (D : FieldData) (d : R D) : logU D (powU D d) = d :=
  (eq_dlogLab_of_pow D (powU D d).ne_zero (val_powU D d).symm).symm

private theorem phase_power (D : FieldData) (u : U D) (s t : R D) :
    D.gen ^ s.val * (u : D.Fq) ^ t.val = (powU D (s + logU D u * t)).val := by
  have hp (n : ℕ) : D.gen ^ (n % (D.q-1)) = D.gen ^ n := by
    rw [← orderOf_gen, pow_mod_orderOf]
  rw [val_powU, ZMod.val_add, ZMod.val_mul, hp, pow_add, hp, pow_mul,
    show D.gen^(logU D u).val = _ from gen_pow_dlogLab D u.ne_zero]

private def pin (D : FieldData) (p : U D × (R D × R D)) : D.Fq × (R D × R D) := (p.1.val,p.2)
private def pout (D : FieldData) (p : (U D × (R D × R D)) × U D) :
    (D.Fq × (R D × R D)) × D.Fq := (pin D p.1,p.2.val)
private theorem pin_inj (D : FieldData) : Function.Injective (pin D) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  exact Prod.ext (Units.ext (congrArg Prod.fst h)) (congrArg (fun p : D.Fq × (R D × R D) => p.2) h)

private theorem pow_oracle :
    UniformlyImplementsOn (fun _ => True)
      (fun D => appendCode (unitCode D) (appendCode (exponentCode D) (exponentCode D)))
      (fun D => appendCode (appendCode (unitCode D) (appendCode (exponentCode D) (exponentCode D))) (unitCode D))
      (fun D => permMat fun p : U D × (R D × R D) => (p,powU D (p.2.1 + logU D p.1 * p.2.2))) := by
  exact restrict_perm fq_powMul_and_exp_uniform.1 pin pout _ pin_inj
    (fun D _ _ h => Prod.ext (pin_inj D (congrArg Prod.fst h)) (Units.ext (congrArg Prod.snd h)))
    (fun D p => Prod.ext rfl (phase_power D p.1 p.2.1 p.2.2))

private theorem lab_width (D : FieldData) : D.labW ≤ 2*(Nat.log 2 D.q+1) := by
  unfold FieldData.labW
  rw [Nat.clog_le_iff_le_pow (by decide)]
  have hq := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.q).le
  calc D.q^2 ≤ (2^(Nat.log 2 D.q+1))^2 := Nat.pow_le_pow_left hq 2
    _ = _ := by rw [← pow_mul]; ring_nf

private theorem r_bound (D : FieldData) : D.r ≤ Nat.log 2 D.q := by
  apply (Nat.le_log_iff_pow_le (by decide) (by have := D.one_lt_q; omega)).mpr
  exact Nat.pow_le_pow_left D.hp.two_le D.r

private theorem with_true {f : FieldData → Str}
    (h : ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ D, g D.encData = f D) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ D, True → g D.encData = f D := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg,fun D _ => he D⟩

private theorem shor_units :
    UniformlyImplementsOn (fun _ => True) unitCode
      (fun D => appendCode (unitCode D) (exponentCode D))
      (fun D => permMat fun u : U D => (u,logU D u)) := by
  apply shorDlog_of_powMul (P := fun _ => True) unitCode (fun D => D.q-1) FieldData.labW logU powU
  · exact fun D _ => Function.LeftInverse.injective (logU_powU D)
  · exact fun D _ => powU_logU D
  · exact fun D _ _ _ h => Units.ext (tagCode_inl_injective D h)
  · intro D _
    have h := D.one_lt_q
    have hsq : D.q^2 ≤ 2^D.labW := Nat.le_pow_clog (by decide) _
    have hq : D.q ≤ D.q^2 := by nlinarith
    omega
  · exact with_true qMinusOne_encBin_poly
  · exact with_true fieldWidths_poly.1
  · exact with_true fieldWidths_poly.2.1
  · exact ⟨2,fun D _ => by nlinarith [lab_width D]⟩
  · refine ⟨3,fun D _ => ?_⟩
    have h := Nat.mul_le_mul (Nat.succ_le_succ (r_bound D)) (lab_width D)
    change (D.r+1)*D.labW ≤ (Nat.log 2 D.q+1)*(2*(Nat.log 2 D.q+1)) at h
    exact h.trans (by ring_nf; omega)
  · exact pow_oracle

private def logged (D : FieldData) (u : U D) : U D × R D := (u,logU D u)
private theorem nonzero_log :
    UniformlyImplementsOn (fun _ => True) unitCode clearedExponentCode
      (fun D => permMat (logU D)) := by
  have hlog := restrict_perm shor_units (fun D => @id (U D)) logged (fun D => @id (U D))
    (fun _ => Function.injective_id) (fun _ _ _ h => congrArg Prod.fst h) (fun _ _ => rfl)
  have hclear := restrict_perm fq_powMul_and_exp_uniform.2
    (fun D (u : U D) => (u.val, logU D u)) (fun D (d : R D) => ((0:D.Fq),d)) logU
    (fun _ _ _ h => Units.ext (congrArg Prod.fst h)) (fun _ _ _ h => congrArg Prod.snd h)
    (by
      intro D u
      exact Prod.ext (sub_eq_zero.mpr (gen_pow_dlogLab D u.ne_zero).symm) rfl)
  have hi := uniformlyImplementsOn_eq (Φ' := fun D => (1 : Matrix (U D) (U D) ℂ)) hlog (by
    intro D _
    ext u v
    simp [permMat,Matrix.one_apply])
  exact uniformlyImplementsOn_eq (uniformlyImplementsOn_seq hi hclear (by simp)) (fun _ _ => Matrix.mul_one _)

private theorem unit_identity :
    UniformlyImplementsOn (fun _ => True) emptyCode emptyCode (fun _ => (1 : Matrix Unit Unit ℂ)) := by
  let f : Str → Str := fun _ => encNat 0 ++ encLayer ([] : List (Instr 0))
  have hf : Automatic.Poly f := Automatic.Poly.const _
  obtain ⟨p⟩ := hf
  refine ⟨fun _ _ => 0, fun _ _ => [], f, 1,
    ⟨((BooleanLists.packProgram.comp p).comp BooleanLists.unpackProgram).stock⟩,fun _ _ _ => rfl,?_,?_⟩
  · simp
  · intro D _ k
    refine ⟨le_rfl,le_rfl,?_⟩
    intro ψ
    simp [circUnitary, Circuit.unitary, act]

private theorem input_inj (D : FieldData) : Function.Injective (splitInput D) := by
  intro a b hab
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp_all [splitInput]

private theorem output_inj (D : FieldData) : Function.Injective (splitOutput D) := by
  rintro (_|a) (_|b) h <;> simp_all [splitOutput]

private theorem output_surj (D : FieldData) : Function.Surjective (splitOutput D) := by
  rintro (⟨⟩|d)
  · exact ⟨none,rfl⟩
  · exact ⟨some d,rfl⟩

private def logField (D : FieldData) (x : D.Fq) : Option D.Lab :=
  if x=0 then none else some (D.dlogLab x)

private theorem logField_inj (D : FieldData) : Function.Injective (logField D) := by
  intro a b he
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp_all [logField]
  rw [← gen_pow_dlogLab D ha, ← gen_pow_dlogLab D hb, he]

private theorem read_matrix (D : FieldData) :
    (sumMat (1 : Matrix Unit Unit ℂ) (permMat (logU D))).submatrix (splitOutput D) (splitInput D) =
      permMat (logField D) := by
  ext c a
  cases c with
  | none => by_cases ha : a=0 <;> simp [splitInput,splitOutput,sumMat,permMat,logField,logU,ha]
  | some d => by_cases ha : a=0 <;> by_cases hd : d=D.dlogLab a <;> simp [splitInput,splitOutput,sumMat,permMat,logField,logU,ha,hd]

private theorem phi_eq (D : FieldData) : permMat (logField D) = phiLog D := by
  ext c a
  cases c with
  | none => by_cases ha : a=0 <;> simp [permMat,logField,phiLog,ha]
  | some d =>
    by_cases ha : a=0
    · simp [permMat,logField,phiLog,ha]
    · have hi : d=D.dlogLab a ↔ D.gen^d.val=a := by
        constructor
        · rintro rfl
          exact gen_pow_dlogLab D ha
        · exact eq_dlogLab_of_pow D ha
      simp [permMat,phiLog,logField,ha,hi]

end FieldLogAssembly

-- Reversible gate compiler, zero test, and uniform binary printer adapted from
-- dmitry, Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f, and
-- marozols, submission 80849078-bad2-4210-b1f7-6725ef84a215 (Apache-2.0).
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.FieldLog QAlgorithms QAlgorithms.Complexity
open GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace FieldLogWires
lemma tagCode_inl_bit (D : FieldData) (x : D.Fq) (k : ℕ) (hk : k < (D.r + 1) * D.labW) :
    D.tagCode (.inl x) ⟨k, hk⟩ =
      (if k < D.labW then false else (D.digit x (k / D.labW - 1)).testBit (k % D.labW)) := by
  have hq : 2 ≤ D.q := D.one_lt_q
  have hL : 0 < D.labW := by
    have : 4 ≤ D.q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
    exact Nat.clog_pos (by decide) (by omega)
  dsimp only [FieldData.tagCode, packNat]
  by_cases h1 : k < D.labW
  · have hdiv0 : k / D.labW = 0 := Nat.div_eq_of_lt h1
    simp [h1, hdiv0]
  · have hdiv_pos : 1 ≤ k / D.labW := Nat.div_pos (not_lt.mp h1) hL
    have hdiv_ne : k / D.labW ≠ 0 := by omega
    simp [h1, hdiv_pos, hdiv_ne]

lemma circUnitary_nil (n : ℕ) : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary]

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ i : ι, act A (ket i) = act B (ket i)) : A = B := by
  ext j i
  have hj := congrFun (congrArg WithLp.ofLp (h i)) j
  simpa [act_ket] using hj

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (i : ι) :
    act (permMat f) (ket i) = ket (f i) := by
  apply WithLp.ofLp_injective; funext j; simp [act_ket, permMat, ket_apply, eq_comm]

lemma permMat_mul {ι : Type} [Fintype ι] [DecidableEq ι] (g f : ι → ι) :
    permMat g * permMat f = permMat (g ∘ f) := by
  apply matrix_eq_of_act_ket; intro i; rw [act_mul, act_permMat, act_permMat, act_permMat]; rfl

lemma embedOp_one {k n : ℕ} (e : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) e = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · rw [if_pos h1]
    by_cases hcomp : y ∘ e = z ∘ e
    · have hyz : y = z := by
        funext a
        by_cases ha : a ∈ Set.range e
        · rcases ha with ⟨i, rfl⟩; exact congrFun hcomp i
        · exact h1 a ha
      subst hyz; simp
    · have hyz : y ≠ z := fun h => hcomp (by subst h; rfl)
      simp [hcomp, hyz]
  · have hyz : y ≠ z := fun h => h1 fun a _ => by subst h; rfl
    rw [if_neg h1, if_neg hyz]

lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl

lemma wire2_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl

lemma wire2_1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire1 i) ↔ a ≠ i := by
    intro a
    constructor
    · intro h heq; apply h; exact ⟨0, by rw [wire1_apply, heq]⟩
    · intro h ⟨b, hb⟩; rw [wire1_apply] at hb; exact h hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire1_apply]
  change (if ∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a then M (y i) (z i) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (fun a ha => h1 a ((hrange a).mp ha)), if_pos h1]
  · rw [if_neg (fun h => h1 fun a ha => h a ((hrange a).mpr ha)), if_neg h1]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Fin n) (hij : i ≠ j) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
        (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) ↔ (a ≠ i ∧ a ≠ j) := by
    intro a
    constructor
    · intro h; exact ⟨fun heq => h ⟨0, by rw [wire2_0, heq]⟩, fun heq => h ⟨1, by rw [wire2_1, heq]⟩⟩
    · rintro ⟨hi, hj⟩ ⟨b, hb⟩
      fin_cases b
      · change wire2 i j hij 0 = a at hb; rw [wire2_0] at hb; exact hi hb.symm
      · change wire2 i j hij 1 = a at hb; rw [wire2_1] at hb; exact hj hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire2_0, wire2_1]
  change (if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a then
      M (y i, y j) (z i, z j) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (fun a ha => let h := (hrange a).mp ha; h1 a h.1 h.2), if_pos h1]
  · rw [if_neg (fun h => h1 fun a hi hj => h a ((hrange a).mpr ⟨hi, hj⟩)), if_neg h1]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z = _
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z i (!z i)
    · subst hy; simp
    · rw [if_neg hy]
      have hne : y i = z i := by
        by_contra h; apply hy; funext a
        by_cases ha : a = i
        · subst ha; cases hyi : y a <;> cases hzi : z a <;> simp_all
        · simp [ha, hother a ha]
      simp [hne]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z i (!z i) := fun h => hother fun a ha => by simp [h, ha]
    rw [if_neg hy]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
    (wire2 i j hij) y z = _
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z j (xor (z j) (z i))
    · subst hy; rw [if_pos rfl, if_pos ⟨by simp [hij], by simp⟩]
    · rw [if_neg hy]
      have hnot : ¬ (y i = z i ∧ y j = xor (z j) (z i)) := by
        rintro ⟨hi, hj⟩; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simp [hj]
        · by_cases hai : a = i
          · subst hai; simp [hi, haj]
          · simp [haj, hother a hai haj]
      rw [if_neg hnot]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z j (xor (z j) (z i)) := fun h => hother fun a _ haj => by simp [h, haj]
    rw [if_neg hy]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (phaseS.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [phaseS]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [phaseS, Matrix.diagonal, hne]
    · rfl

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [gateT]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [gateT, Matrix.diagonal, hne]
    · rfl

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_f : Function.update q i false = y ↔ y i = false := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    have hy_t : Function.update q i true = y ↔ y i = true := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    cases hyi : y i
    · have hf : Function.update q i false = y := hy_f.mpr hyi
      have ht : Function.update q i true ≠ y := fun h => by have := hy_t.mp h; simp_all
      rw [if_pos hf, if_neg ht]; cases hqi : q i <;> simp
    · have hf : Function.update q i false ≠ y := fun h => by have := hy_f.mp h; simp_all
      have ht : Function.update q i true = y := hy_t.mpr hyi
      rw [if_neg hf, if_pos ht]; cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hf : Function.update q i false ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    have ht : Function.update q i true ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    rw [if_neg hf, if_neg ht]; simp

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  have h : tdg i = ([.s i] ++ [.s i]) ++ ([.s i] ++ [.t i]) := rfl
  rw [h, circUnitary_append, circUnitary_append, circUnitary_append, act_mul, act_mul, act_mul]
  simp only [act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]
    congr 1
    rw [Complex.I_mul_I]
    ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using (congrArg (fun r : ℝ => (r : ℂ)) hr)

def q3 (a b c : Bool) : Qubits 3
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl

@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl

@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  ext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c x : Bool) : Function.update (q3 a b c) 2 x = q3 a b x := by
  ext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c x : Bool) : Function.update (q3 a b c) 1 x = q3 a x c := by
  ext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, smul_add, smul_smul]
  rw [add_add_add_comm]; congr 1
  · rw [← add_smul]; congr 1; ring
  · rw [← add_smul]; congr 1; ring

lemma ket3_cnot12 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 1 2 (by decide)]) (ket3 a b α β) =
      if b then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_1, q3_2, update_q3_2]
  cases b <;> simp [add_comm]

lemma ket3_cnot02 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 0 2 (by decide)]) (ket3 a b α β) =
      if a then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_0, q3_2, update_q3_2]
  cases a <;> simp [add_comm]

lemma ket3_t2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.t 2]) (ket3 a b α β) =
      ket3 a b α (Complex.exp (Complex.I * Real.pi / 4) * β) := by
  simp only [ket3, act_add, act_smul, act_t_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ket3_tdg2 (a b : Bool) (α β : ℂ) :
    act (circUnitary (tdg 2)) (ket3 a b α β) =
      ket3 a b α ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * β) := by
  simp only [ket3, act_add, act_smul, act_tdg_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

def ccx3Mid : List (Instr 3) :=
  [.h 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .h 2]

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ [.t 1, .cnot 0 1 (by decide), .t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)]

lemma ccx3_length_eq : ccx3.length = 24 := rfl

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z; rw [← mul_assoc, omega_sq]
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  have hsplit : ccx3Mid =
      [.h 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.h 2] := by simp [ccx3Mid, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]
  simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02,
        if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 true false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_pos rfl, ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true,
        ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false true (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl, ket3_t2, hω2, ket3_h2]
      have h1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * β₀) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have h2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * α₀) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true (s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))))
        (s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))) = _
      rw [h1, h2]; cases c <;> simp [ket3, α₀, β₀]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  rw [q3_eq_iff q]
  change act (circUnitary ccx3) (ket (q3 (q 0) (q 1) (q 2))) =
      ket (Function.update (q3 (q 0) (q 1) (q 2)) 2 (xor (q 2) (q 0 && q 1)))
  rw [update_q3_2]
  have hsplit : ccx3 =
      ccx3Mid ++ [.t 1] ++ [.cnot 0 1 (by decide)] ++ [.t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)] := by
    simp [ccx3, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket]
  change act (circUnitary [.cnot 0 1 (by decide)]) (act (circUnitary (tdg 1))
    (act (circUnitary [.t 0]) (act (circUnitary [.cnot 0 1 (by decide)])
      (act (circUnitary [.t 1]) ((if q 0 && q 1 then -Complex.I else 1) •
        ket (q3 (q 0) (q 1) (xor (q 2) (q 0 && q 1)))))))) = _
  have hω1 : Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) = 1 := by
    calc Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4))
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  have hω2 : (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4)
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  cases h0 : q 0 <;> cases h1 : q 1
  · simp only [act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, ↓reduceIte, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, smul_smul, hω2, one_smul]

lemma circUnitary_ccx3 :
    circUnitary ccx3 =
      permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  apply matrix_eq_of_act_ket; intro q; rw [act_ccx3_ket, act_permMat]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i; have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]; congr 1; exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha; have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu; funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    refine Finset.sum_nbij' mkU (fun (u : Qubits n) (i : Fin k) => u (w i)) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u _; exact Finset.mem_univ _
    · intro v _; funext i; exact hmkU_w v i
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _; have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]; symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff : ((∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin m, b ∉ Set.range w → y (e b) = z (e b))) ↔
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) := by
    constructor
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · rcases hae with ⟨b, rfl⟩; exact h2 b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
      · exact h1 a hae
    · intro h
      refine ⟨fun a ha => h a fun ⟨i, hi⟩ => ha ⟨w i, by simpa using hi⟩, ?_⟩
      intro b hb; apply h (e b); rintro ⟨i, hi⟩; exact hb ⟨i, e.injective hi⟩
  have hc1 : (y ∘ e) ∘ w = y ∘ ⇑(w.trans e) := rfl
  have hc2 : (z ∘ e) ∘ w = z ∘ ⇑(w.trans e) := rfl
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · by_cases h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b
    · have h3 : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, hc1, hc2]
    · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3]
  · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (ins : Instr m) :
    embedOp (instrApp (mapInstr e ins)).gate.mat (instrApp (mapInstr e ins)).wires =
      embedOp (instrApp ins).gate.mat ((instrApp ins).wires.trans e) := by
  cases ins with
  | h i | s i | t i | x i => simp only [mapInstr, instrApp]; congr 1
  | cnot i j hij => simp only [mapInstr, instrApp]; congr 1; ext a; fin_cases a <;> rfl

lemma circUnitary_mapCirc {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g c ih =>
    have hc1 : mapCirc e (g :: c) = [mapInstr e g] ++ mapCirc e c := rfl
    have hc2 : g :: c = [g] ++ c := rfl
    rw [hc1, hc2, circUnitary_append, circUnitary_append, ih, embedOp_mul]
    congr 1
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    rw [instrApp_mapInstr, ← embedOp_trans]

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp] lemma wire3_0 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := rfl

@[simp] lemma wire3_1 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := rfl

@[simp] lemma wire3_2 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := rfl

lemma embedOp_wire3_ccx {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    embedOp (permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))))
        (wire3 i j k hij hik hjk) =
      permMat (fun q : Qubits n => Function.update q k (xor (q k) (q i && q j))) := by
  let e := wire3 i j k hij hik hjk
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z k (xor (z k) (z i && z j))
  · subst hy; rw [if_pos rfl, if_pos]
    · rw [if_pos]; funext a
      match a with
      | ⟨0, _⟩ => change Function.update z k (xor (z k) (z i && z j)) i = z i; exact Function.update_of_ne hik _ _
      | ⟨1, _⟩ => change Function.update z k (xor (z k) (z i && z j)) j = z j; exact Function.update_of_ne hjk _ _
      | ⟨2, _⟩ => change Function.update z k (xor (z k) (z i && z j)) k = xor (z k) (z i && z j); exact Function.update_self _ _ _
    · intro a ha; have hak : a ≠ k := fun heq => ha ⟨2, by rw [wire3_2, heq]⟩; simp [hak]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ e = Function.update (z ∘ e) 2 (xor ((z ∘ e) 2) ((z ∘ e) 0 && (z ∘ e) 1))
      · exfalso; apply hy; funext a
        by_cases hak : a = k
        · rw [hak]; simpa [e] using congrFun h2 2
        · by_cases hai : a = i
          · rw [hai, Function.update_of_ne hik]; simpa [e] using congrFun h2 0
          · by_cases haj : a = j
            · rw [haj, Function.update_of_ne hjk]; simpa [e] using congrFun h2 1
            · have ha_range : a ∉ Set.range e := by
                rintro ⟨⟨b, hb_lt⟩, hb⟩
                rcases b with _ | _ | _ | _
                · change wire3 i j k hij hik hjk 0 = a at hb; rw [wire3_0] at hb; exact hai hb.symm
                · change wire3 i j k hij hik hjk 1 = a at hb; rw [wire3_1] at hb; exact haj hb.symm
                · change wire3 i j k hij hik hjk 2 = a at hb; rw [wire3_2] at hb; exact hak hb.symm
                · omega
              simpa [hak] using h1 a ha_range
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

abbrev Op := ℕ × ℕ × ℕ × ℕ

@[reducible] def opX (i : ℕ) : Op := (0, i, 0, 0)

@[reducible] def opCnot (c t : ℕ) : Op := (1, c, t, 0)

@[reducible] def opCcx (a b c : ℕ) : Op := (2, a, b, c)

def evalOp (op : Op) (s : ℕ → Bool) : ℕ → Bool :=
  if op.1 = 0 then Function.update s op.2.1 (!s op.2.1)
  else if op.1 = 1 then Function.update s op.2.2.1 (xor (s op.2.2.1) (s op.2.1))
  else if op.1 = 2 then Function.update s op.2.2.2 (xor (s op.2.2.2) (s op.2.1 && s op.2.2.1))
  else s

def evalOps (ops : List Op) (s : ℕ → Bool) : ℕ → Bool :=
  ops.foldl (fun st op => evalOp op st) s

def ValidOp (W : ℕ) (op : Op) : Prop :=
  (op.1 = 0 ∧ op.2.1 < W) ∨
  (op.1 = 1 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1) ∨
  (op.1 = 2 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
    op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2)

def opTarget (op : Op) : ℕ :=
  if op.1 = 0 then op.2.1 else if op.1 = 1 then op.2.2.1 else op.2.2.2

def opAllWires (P : ℕ → Prop) (op : Op) : Prop :=
  (op.1 = 0 ∧ P op.2.1) ∨
  (op.1 = 1 ∧ P op.2.1 ∧ P op.2.2.1) ∨
  (op.1 = 2 ∧ P op.2.1 ∧ P op.2.2.1 ∧ P op.2.2.2)

@[simp] lemma evalOps_nil (s : ℕ → Bool) : evalOps [] s = s := rfl

@[simp] lemma evalOps_cons (op : Op) (ops : List Op) (s : ℕ → Bool) :
    evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl

@[simp] lemma evalOps_append (l₁ l₂ : List Op) (s : ℕ → Bool) :
    evalOps (l₁ ++ l₂) s = evalOps l₂ (evalOps l₁ s) := List.foldl_append

lemma evalOp_involutive {W : ℕ} {op : Op} (hv : ValidOp W op) (s : ℕ → Bool) :
    evalOp op (evalOp op s) = s := by
  funext k
  rcases hv with ⟨h0, _⟩ | ⟨h1, _, _, hne⟩ | ⟨h2, _, _, _, _, h13, h23⟩
  · simp only [evalOp, h0, ↓reduceIte]; by_cases hk : k = op.2.1 <;> simp [hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases hk : k = op.2.2.1
    · subst hk; simp only [Function.update_self, Function.update_of_ne hne]
      cases s op.2.1 <;> cases s op.2.2.1 <;> rfl
    · simp [hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases hk : k = op.2.2.2
    · subst hk; simp only [Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23]
      cases s op.2.1 <;> cases s op.2.2.1 <;> cases s op.2.2.2 <;> rfl
    · simp [hk]

lemma evalOps_reverse {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) (s : ℕ → Bool) :
    evalOps ops.reverse (evalOps ops s) = s := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    rw [List.reverse_cons, evalOps_append]
    have hs1 : evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl
    rw [hs1, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)) (evalOp op s), evalOps_cons, evalOps_nil]
    exact evalOp_involutive (hv op List.mem_cons_self) s

lemma evalOp_outside (op : Op) (s : ℕ → Bool) {k : ℕ} (hk : opTarget op ≠ k) :
    evalOp op s k = s k := by
  unfold evalOp
  split_ifs with h0 h1 h2
  · have hne : k ≠ op.2.1 := fun h => hk (by simp [opTarget, h0, h]); simp [hne]
  · have hne : k ≠ op.2.2.1 := fun h => hk (by simp [opTarget, h1, h]); simp [hne]
  · have hne : k ≠ op.2.2.2 := fun h => hk (by simp [opTarget, h2, h]); simp [hne]
  · rfl

lemma evalOps_unchanged (ops : List Op) (s : ℕ → Bool) {k : ℕ} (hk : ∀ op ∈ ops, opTarget op ≠ k) :
    evalOps ops s k = s k := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [evalOps_cons, ih (evalOp op s) (fun g hg => hk g (List.mem_cons_of_mem op hg))]
    exact evalOp_outside op s (hk op List.mem_cons_self)

lemma opAllWires_target {P : ℕ → Prop} {op : Op} (h : opAllWires P op) : P (opTarget op) := by
  rcases h with ⟨h0, h1⟩ | ⟨h1, _, h2⟩ | ⟨h2, _, _, h3⟩
  · simpa [opTarget, h0] using h1
  · simpa [opTarget, h1] using h2
  · simpa [opTarget, h2] using h3

lemma evalOp_congr_on (P : ℕ → Prop) {op : Op} (hp : opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOp op s₁ k = evalOp op s₂ k := by
  intro k hk
  rcases hp with ⟨h0, h1⟩ | ⟨h1, ha, hb⟩ | ⟨h2, ha, hb, hc⟩
  · simp only [evalOp, h0, ↓reduceIte]
    by_cases heq : k = op.2.1
    · subst heq; simp [hs _ hk]
    · simp [heq, hs k hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases heq : k = op.2.2.1
    · subst heq; simp [hs _ ha, hs _ hb]
    · simp [heq, hs k hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases heq : k = op.2.2.2
    · subst heq; simp [hs _ ha, hs _ hb, hs _ hc]
    · simp [heq, hs k hk]

lemma evalOps_congr_on (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk; rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hp g (List.mem_cons_of_mem op hg))
      (evalOp_congr_on P (hp op List.mem_cons_self) hs) k hk

lemma evalOps_preserves_not (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    (s : ℕ → Bool) : ∀ k, ¬ P k → evalOps ops s k = s k := by
  intro k hnk
  exact evalOps_unchanged ops s fun op hop heq => hnk (heq ▸ opAllWires_target (hp op hop))

lemma evalOps_bennett_at {W : ℕ} (outP : ℕ → Prop) (compOps copyOps : List Op) (s : ℕ → Bool)
    (hcompV : ∀ op ∈ compOps, ValidOp W op)
    (hcompW : ∀ op ∈ compOps, opAllWires (fun k => ¬ outP k) op)
    (hcopy_out : ∀ k, ¬ outP k → evalOps copyOps (evalOps compOps s) k = evalOps compOps s k) :
    (∀ k, ¬ outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k = s k) ∧
    (∀ k, outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k =
      evalOps copyOps (evalOps compOps s) k) := by
  have hrevW : ∀ op ∈ compOps.reverse, opAllWires (fun k => ¬ outP k) op := fun op hop =>
    hcompW op (List.mem_reverse.mp hop)
  rw [evalOps_append, evalOps_append]
  constructor
  · intro k hk
    have hcongr := evalOps_congr_on (fun j => ¬ outP j) compOps.reverse hrevW hcopy_out k hk
    rw [hcongr, evalOps_reverse compOps hcompV s]
  · intro k hk
    exact evalOps_preserves_not (fun j => ¬ outP j) compOps.reverse hrevW _ k (not_not.mpr hk)

def expandOp (W : ℕ) (op : Op) : List (Instr W) :=
  if op.1 = 0 then
    if hi : op.2.1 < W then [.x ⟨op.2.1, hi⟩] else []
  else if op.1 = 1 then
    if hct : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1 then
      [.cnot ⟨op.2.1, hct.1⟩ ⟨op.2.2.1, hct.2.1⟩ (fun h => hct.2.2 (congrArg Fin.val h))]
    else []
  else if op.1 = 2 then
    if habc : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
        op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2 then
      mapCirc (wire3 ⟨op.2.1, habc.1⟩ ⟨op.2.2.1, habc.2.1⟩ ⟨op.2.2.2, habc.2.2.1⟩
        (fun h => habc.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.2 (congrArg Fin.val h))) ccx3
    else []
  else []

def compileOps (W : ℕ) (ops : List Op) : List (Instr W) :=
  ops.flatMap (expandOp W)

lemma expandOp_length_le (W : ℕ) (op : Op) : (expandOp W op).length ≤ 24 := by
  unfold expandOp; split_ifs; all_goals simp [mapCirc, ccx3_length_eq]

lemma compileOps_length_le (W : ℕ) (ops : List Op) :
    (compileOps W ops).length ≤ 24 * ops.length := by
  induction ops with
  | nil => simp [compileOps]
  | cons op ops ih =>
    simp only [compileOps, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := expandOp_length_le W op
    have h2 : (ops.flatMap (expandOp W)).length ≤ 24 * ops.length := ih
    omega

def toInf {W : ℕ} (q : Qubits W) : ℕ → Bool := fun k => if hk : k < W then q ⟨k, hk⟩ else false

def ofInf {W : ℕ} (s : ℕ → Bool) : Qubits W := fun i => s i.val

@[simp] lemma ofInf_toInf {W : ℕ} (q : Qubits W) : ofInf (toInf q) = q := by
  funext i; simp [ofInf, toInf, i.isLt]

lemma toInf_ofInf_agree {W : ℕ} (s : ℕ → Bool) : ∀ k < W, toInf (ofInf s : Qubits W) k = s k := by
  intro k hk; simp [toInf, ofInf, hk]

lemma evalOp_agree {W : ℕ} {op : Op} (hv : ValidOp W op) {s₁ s₂ : ℕ → Bool}
    (hs : ∀ k < W, s₁ k = s₂ k) : ∀ k < W, evalOp op s₁ k = evalOp op s₂ k := by
  have hop : opAllWires (fun k => k < W) op := by
    rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, _⟩ | ⟨h2, ha, hb, hc, _, _, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h1, ha, hb⟩)
    · exact Or.inr (Or.inr ⟨h2, ha, hb, hc⟩)
  exact evalOp_congr_on (fun k => k < W) hop hs

lemma evalOps_agree {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k < W, s₁ k = s₂ k) :
    ∀ k < W, evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk; rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (evalOp_agree (hv op List.mem_cons_self) hs) k hk

lemma circUnitary_expandOp {W : ℕ} {op : Op} (hv : ValidOp W op) :
    circUnitary (expandOp W op) = permMat (fun q : Qubits W => ofInf (evalOp op (toInf q))) := by
  rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, hne⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
  · simp only [expandOp, h0, ↓reduceIte, ↓reduceDIte, h1, instr_x_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h0, ↓reduceIte, Function.update_apply]
    by_cases ha' : a.val = op.2.1
    · have : a = ⟨op.2.1, h1⟩ := Fin.ext ha'; subst this; simp [h1]
    · have : a ≠ ⟨op.2.1, h1⟩ := fun h => ha' (congrArg Fin.val h); simp [ha', this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_pos h1, dif_pos ⟨ha, hb, hne⟩, instr_cnot_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.1
    · have : a = ⟨op.2.2.1, hb⟩ := Fin.ext h; subst this; simp [ha, hb]
    · have : a ≠ ⟨op.2.2.1, hb⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_neg (by omega), if_pos h2,
      dif_pos ⟨ha, hb, hc, h12, h13, h23⟩, circUnitary_mapCirc, circUnitary_ccx3, embedOp_wire3_ccx]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.2
    · have : a = ⟨op.2.2.2, hc⟩ := Fin.ext h; subst this; simp [ha, hb, hc]
    · have : a ≠ ⟨op.2.2.2, hc⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this, a.isLt]

lemma circUnitary_compileOps {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    circUnitary (compileOps W ops) = permMat (fun q : Qubits W => ofInf (evalOps ops (toInf q))) := by
  induction ops with
  | nil =>
    simp only [compileOps, List.flatMap_nil, circUnitary_nil, evalOps_nil, ofInf_toInf]
    ext y z; simp [permMat, Matrix.one_apply]
  | cons op ops ih =>
    have hc : compileOps W (op :: ops) = expandOp W op ++ compileOps W ops := rfl
    rw [hc, circUnitary_append, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)),
      circUnitary_expandOp (hv op List.mem_cons_self), permMat_mul]
    congr 1; funext q i; simp only [Function.comp_apply, ofInf]
    exact evalOps_agree ops (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (toInf_ofInf_agree (evalOp op (toInf q))) i.val i.isLt

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega

def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ :=
  fuel.filter (fun i => decide (i < n))

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]

lemma rangeFuel_eq_range {N n : ℕ} (hn : n ≤ N) :
    rangeFuel (List.range N) n = List.range n := filter_range_lt_eq hn

def swapRangeOps (fuel : List ℕ) (a b len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])

lemma swapRangeOps_valid {W N a b len : ℕ} (hN : len ≤ N) (ha : a + len ≤ W) (hb : b + len ≤ W)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) :
    ∀ op ∈ swapRangeOps (List.range N) a b len, ValidOp W op := by
  intro op hop
  simp only [swapRangeOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl⟩ <;> dsimp only [ValidOp, opCnot]
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma swapRangeOps_eval {N a b len : ℕ} (hN : len ≤ N)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) (s : ℕ → Bool) :
    ∀ k, evalOps (swapRangeOps (List.range N) a b len) s k =
      if a ≤ k ∧ k < a + len then s (b + (k - a))
      else if b ≤ k ∧ k < b + len then s (a + (k - b))
      else s k := by
  have hstep : ∀ (i : ℕ) (_hi : i < len) (st : ℕ → Bool) k,
      evalOps [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)] st k =
        if k = a + i then st (b + i) else if k = b + i then st (a + i) else st k := by
    intro i hi st k
    have hne : a + i ≠ b + i := by omega
    simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      Function.update_apply]
    by_cases ha : k = a + i
    · rw [ha]; simp only [↓reduceIte, hne]; cases st (b + i) <;> cases st (a + i) <;> rfl
    · by_cases hb : k = b + i
      · rw [hb]; have hba : b + i ≠ a + i := hne.symm
        simp only [↓reduceIte, hba, hne]; cases st (b + i) <;> cases st (a + i) <;> rfl
      · simp only [if_neg ha, if_neg hb]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])) s k =
        if a ≤ k ∧ k < a + m then s (b + (k - a))
        else if b ≤ k ∧ k < b + m then s (a + (k - b))
        else s k := by
    intro m hm; induction m with
    | zero => intro k; simp; split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      rw [hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)]
      have hst := ih (Nat.le_of_lt hm); rw [hst, hst, hst]
      by_cases hka : k = a + m
      · rw [hka]
        have h1 : a ≤ a + m ∧ a + m < a + (m + 1) := by omega
        have h2 : ¬ (a ≤ b + m ∧ b + m < a + m) := by omega
        have h3 : ¬ (b ≤ b + m ∧ b + m < b + m) := by omega
        rw [if_pos rfl, if_pos h1, if_neg h2, if_neg h3]; congr 1; omega
      · by_cases hkb : k = b + m
        · rw [hkb]; have hna0 : b + m ≠ a + m := by omega
          have h1 : ¬ (a ≤ b + m ∧ b + m < a + (m + 1)) := by omega
          have h2 : b ≤ b + m ∧ b + m < b + (m + 1) := by omega
          have h3 : ¬ (a ≤ a + m ∧ a + m < a + m) := by omega
          have h4 : ¬ (b ≤ a + m ∧ a + m < b + m) := by omega
          rw [if_neg hna0, if_pos rfl, if_neg h1, if_pos h2, if_neg h3, if_neg h4]; congr 1; omega
        · rw [if_neg hka, if_neg hkb]; split_ifs <;> first | (congr 1; omega) | rfl
  intro k; simpa [swapRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k

def allZeroLoop (accStart idx : ℕ) : List ℕ → List Op
  | [] => []
  | w :: ws => opCcx (accStart + idx) w (accStart + idx + 1) :: allZeroLoop accStart (idx + 1) ws

def allZeroInner (ws : List ℕ) (accStart : ℕ) : List Op :=
  match ws with
  | [] => []
  | w :: rest => ws.map opX ++ [opCnot w accStart] ++ allZeroLoop accStart 0 rest

def allZeroFlagOps (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  match ws with
  | [] => [opX flag]
  | w :: rest =>
    let comp := allZeroInner (w :: rest) accStart
    comp ++ [opCnot (accStart + rest.length) flag] ++ comp.reverse

lemma map_opX_valid {W : ℕ} (ws : List ℕ) (hw : ∀ w ∈ ws, w < W) :
    ∀ op ∈ ws.map opX, ValidOp W op := by
  intro op hop; rcases List.mem_map.mp hop with ⟨w, hw_mem, rfl⟩
  exact Or.inl ⟨rfl, hw w hw_mem⟩

lemma map_opX_wires {P : ℕ → Prop} (ws : List ℕ) (hw : ∀ w ∈ ws, P w) :
    ∀ op ∈ ws.map opX, opAllWires P op := by
  intro op hop; rcases List.mem_map.mp hop with ⟨w, hw_mem, rfl⟩
  exact Or.inl ⟨rfl, hw w hw_mem⟩

lemma map_opX_eval (ws : List ℕ) (hnodup : ws.Nodup) (s : ℕ → Bool) :
    ∀ k, evalOps (ws.map opX) s k = if k ∈ ws then !(s k) else s k := by
  induction ws generalizing s with
  | nil => intro k; simp
  | cons w ws ih =>
    intro k
    have hnd := List.nodup_cons.mp hnodup
    rw [List.map_cons, evalOps_cons, ih hnd.2]
    simp only [evalOp, opX, ↓reduceIte, Function.update_apply, List.mem_cons]
    by_cases hkw : k = w
    · subst hkw; simp [hnd.1]
    · simp [hkw]

lemma allZeroLoop_valid {W accStart : ℕ} :
    ∀ (ws : List ℕ) (idx : ℕ), (∀ w ∈ ws, w < W) → accStart + idx + ws.length < W →
      (∀ w ∈ ws, w < accStart + idx ∨ accStart + idx + ws.length + 1 ≤ w) →
      ∀ op ∈ allZeroLoop accStart idx ws, ValidOp W op
  | [], _, _, _, _, _, hop => by cases hop
  | w :: ws, idx, hw, hacc, hdisj, op, hop => by
    simp only [allZeroLoop, List.mem_cons] at hop
    simp only [List.length_cons] at hacc hdisj
    have hw_lt : w < W := hw w List.mem_cons_self
    have hwd : w < accStart + idx ∨ accStart + idx + (ws.length + 1) + 1 ≤ w := hdisj w List.mem_cons_self
    rcases hop with rfl | hop'
    · dsimp only [ValidOp, opCcx]; exact Or.inr (Or.inr ⟨rfl, by omega, hw_lt, by omega, by omega, by omega, by omega⟩)
    · refine allZeroLoop_valid ws (idx + 1) (fun u hu => hw u (List.mem_cons_of_mem w hu)) (by omega) ?_ op hop'
      intro u hu
      have hud := hdisj u (List.mem_cons_of_mem w hu)
      omega

lemma allZeroLoop_wires {P : ℕ → Prop} (accStart : ℕ) :
    ∀ (ws : List ℕ) (idx : ℕ), (∀ w ∈ ws, P w) → (∀ j ≤ ws.length, P (accStart + idx + j)) →
      ∀ op ∈ allZeroLoop accStart idx ws, opAllWires P op
  | [], _, _, _, _, hop => by cases hop
  | w :: ws, idx, hw, hacc, op, hop => by
    simp only [allZeroLoop, List.mem_cons] at hop
    rcases hop with rfl | hop'
    · exact Or.inr (Or.inr ⟨rfl, hacc 0 (Nat.zero_le _), hw w List.mem_cons_self,
        by rw [Nat.add_assoc]; exact hacc 1 (by simp)⟩)
    · refine allZeroLoop_wires accStart ws (idx + 1) (fun u hu => hw u (List.mem_cons_of_mem w hu)) ?_ op hop'
      intro j hj
      have := hacc (j + 1) (by simp at hj ⊢; omega)
      rwa [show accStart + idx + (j + 1) = accStart + (idx + 1) + j by omega] at this

lemma allZeroLoop_eval (accStart : ℕ) :
    ∀ (ws : List ℕ) (idx : ℕ) (s : ℕ → Bool),
      (∀ w ∈ ws, w < accStart + idx + 1 ∨ accStart + idx + ws.length + 1 ≤ w) →
      (∀ j < ws.length, s (accStart + idx + j + 1) = false) →
      (∀ k, ¬ (accStart + idx + 1 ≤ k ∧ k < accStart + idx + ws.length + 1) →
        evalOps (allZeroLoop accStart idx ws) s k = s k) ∧
      evalOps (allZeroLoop accStart idx ws) s (accStart + idx + ws.length) =
        (s (accStart + idx) && ws.all s)
  | [], idx, s, _, _ => ⟨fun k _ => rfl, by simp [allZeroLoop]⟩
  | w :: ws, idx, s, hdisj, hzero => by
    have hst1 : evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s (accStart + idx + 1) =
        (s (accStart + idx) && s w) := by
      have hne1 : accStart + idx + 1 ≠ accStart + idx := by omega
      have hwd := hdisj w List.mem_cons_self
      have hne2 : accStart + idx + 1 ≠ w := by simp at hwd; omega
      simp [evalOp, Function.update_apply, hzero 0 (by simp)]
    have ih := allZeroLoop_eval accStart ws (idx + 1) (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s)
      (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega)
      (fun j hj => by
        have hne : accStart + (idx + 1) + j + 1 ≠ accStart + idx + 1 := by omega
        simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          Function.update_of_ne hne]
        have hz := hzero (j + 1) (by simp at hj ⊢; omega)
        rwa [show accStart + idx + (j + 1) + 1 = accStart + (idx + 1) + j + 1 by omega] at hz)
    constructor
    · intro k hk
      rw [allZeroLoop, evalOps_cons, ih.1 k (by simp at hk ⊢; omega)]
      have hne : k ≠ accStart + idx + 1 := by simp at hk; omega
      simp [evalOp, opCcx, Function.update_of_ne hne]
    · have heq : accStart + idx + (w :: ws).length = accStart + (idx + 1) + ws.length := by simp; omega
      rw [allZeroLoop, evalOps_cons, heq, ih.2]
      rw [show accStart + (idx + 1) = accStart + idx + 1 by omega, hst1]
      have hnw : ∀ u ∈ w :: ws, u ≠ accStart + idx + 1 := fun u hu => by
        have := hdisj u hu; simp at this; omega
      have hws : ws.all (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s) = ws.all s := by
        have hind : ∀ l : List ℕ, (∀ u ∈ l, u ≠ accStart + idx + 1) →
            l.all (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s) = l.all s := fun l hl => by
          induction l with
          | nil => rfl
          | cons u us ihu =>
            simp only [List.all_cons]
            have hueq : evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s u = s u := by
              simp [evalOp, opCcx, Function.update_of_ne (hl u List.mem_cons_self)]
            rw [hueq, ihu (fun v hv => hl v (List.mem_cons_of_mem u hv))]
        exact hind ws (fun u hu => hnw u (List.mem_cons_of_mem w hu))
      rw [List.all_cons, hws, Bool.and_assoc]

lemma allZeroFlagOps_valid {W : ℕ} (ws : List ℕ) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, w < W) (hacc : accStart + ws.length ≤ W) (hflag : flag < W)
    (hdisj : ∀ w ∈ ws, w < accStart ∨ accStart + ws.length ≤ w)
    (hfw : flag ∉ ws) (hfa : flag < accStart ∨ accStart + ws.length ≤ flag) :
    ∀ op ∈ allZeroFlagOps ws accStart flag, ValidOp W op := by
  cases ws with
  | nil => intro op hop; simp only [allZeroFlagOps, List.mem_singleton] at hop; subst hop; exact Or.inl ⟨rfl, hflag⟩
  | cons w rest =>
    intro op hop
    simp only [allZeroFlagOps, allZeroInner, List.mem_append, List.mem_reverse, List.mem_singleton] at hop
    have hacc_lt : accStart + rest.length < W := by simp at hacc; omega
    rcases hop with (((h1 | rfl) | h3) | rfl) | ((h4 | rfl) | h6)
    · exact map_opX_valid (w :: rest) hw op h1
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, by simp at hacc; omega,
        by have := hdisj w List.mem_cons_self; simp at this; omega⟩)
    · exact allZeroLoop_valid rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (by simp at hacc ⊢; omega) (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega) op h3
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hacc_lt, hflag, by simp at hfa; omega⟩)
    · exact map_opX_valid (w :: rest) hw op h4
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, by simp at hacc; omega,
        by have := hdisj w List.mem_cons_self; simp at this; omega⟩)
    · exact allZeroLoop_valid rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (by simp at hacc ⊢; omega) (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega) op h6

lemma allZeroFlagOps_eval {W : ℕ} (ws : List ℕ) (hnodup : ws.Nodup) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, w < W) (hacc : accStart + ws.length ≤ W) (hflag : flag < W)
    (hdisj : ∀ w ∈ ws, w < accStart ∨ accStart + ws.length ≤ w)
    (hfw : flag ∉ ws) (hfa : flag < accStart ∨ accStart + ws.length ≤ flag)
    (s : ℕ → Bool) (hzero : ∀ j < ws.length, s (accStart + j) = false) :
    (∀ k, k ≠ flag → evalOps (allZeroFlagOps ws accStart flag) s k = s k) ∧
    evalOps (allZeroFlagOps ws accStart flag) s flag = xor (s flag) (ws.all fun w => !(s w)) := by
  cases ws with
  | nil =>
    refine ⟨fun k hk => ?_, ?_⟩
    · simp [allZeroFlagOps, evalOp, hk]
    · simp [allZeroFlagOps, evalOp]
  | cons w rest =>
    let comp := allZeroInner (w :: rest) accStart
    have hcompV : ∀ op ∈ comp, ValidOp W op := by
      intro op hop
      have := allZeroFlagOps_valid (w :: rest) accStart flag hw hacc hflag hdisj hfw hfa op
      exact this (by simp [allZeroFlagOps, comp, hop])
    have hcompW : ∀ op ∈ comp, opAllWires (fun k => k ≠ flag) op := by
      intro op hop
      simp only [comp, allZeroInner, List.mem_append, List.mem_singleton] at hop
      rcases hop with (h1 | rfl) | h3
      · exact map_opX_wires (w :: rest) (fun u hu => by intro heq; rw [heq] at hu; exact hfw hu) op h1
      · refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
        · dsimp only [opCnot]; intro heq; rw [heq] at hfw; exact hfw List.mem_cons_self
        · dsimp only [opCnot]; intro heq; rw [← heq] at hfa; simp at hfa
      · exact allZeroLoop_wires accStart rest 0 (fun u hu => by intro heq; rw [heq] at hu; exact hfw (List.mem_cons_of_mem w hu))
          (fun j hj => by intro heq; rw [← heq] at hfa; simp at hfa; omega) op h3
    obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps ((w :: rest).map opX) s = s1 := ⟨_, rfl⟩
    have hs1 : ∀ k, s1 k = if k ∈ w :: rest then !(s k) else s k := fun k => by
      rw [← hs1_def]; exact map_opX_eval (w :: rest) hnodup s k
    obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opCnot w accStart) s1 = s2 := ⟨_, rfl⟩
    have hwa : w ≠ accStart := by have := hdisj w List.mem_cons_self; simp at this; omega
    have hs2 : ∀ k, s2 k = if k = accStart then !(s w) else s1 k := fun k => by
      rw [← hs2_def]
      simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
      by_cases hk : k = accStart
      · rw [if_pos hk, if_pos hk]
        have hw0 : s1 accStart = false := by
          rw [hs1, if_neg (fun hm => by have := hdisj accStart hm; simp at this)]
          exact hzero 0 (by simp)
        have hsw : s1 w = !(s w) := by rw [hs1, if_pos List.mem_cons_self]
        rw [hw0, hsw, Bool.false_xor]
      · rw [if_neg hk, if_neg hk]
    have hloop := allZeroLoop_eval accStart rest 0 s2
      (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega)
      (fun j hj => by
        have hne : accStart + 0 + j + 1 ≠ accStart := by omega
        rw [hs2, if_neg hne, hs1, if_neg (fun hm => by have := hdisj _ hm; simp at this; omega)]
        exact hzero (j + 1) (by simp at hj ⊢; omega))
    have hcomp_eval : evalOps comp s (accStart + rest.length) = (w :: rest).all (fun u => !(s u)) := by
      dsimp only [comp, allZeroInner]
      rw [evalOps_append, evalOps_append, hs1_def, evalOps_cons, evalOps_nil, hs2_def,
        show accStart + rest.length = accStart + 0 + rest.length by omega, hloop.2,
        show accStart + 0 = accStart by omega, hs2, if_pos rfl]
      have hrest_eq : rest.all s2 = rest.all (fun u => !(s u)) := by
        have hpt : ∀ u ∈ rest, s2 u = !(s u) := fun u hu => by
          have hu_a : u ≠ accStart := by have := hdisj u (List.mem_cons_of_mem w hu); simp at this; omega
          rw [hs2, if_neg hu_a, hs1, if_pos (List.mem_cons_of_mem w hu)]
        cases h1 : rest.all s2 <;> cases h2 : rest.all (fun u => !(s u))
        · rfl
        · rw [List.all_eq_true] at h2
          have : rest.all s2 = true := List.all_eq_true.mpr fun u hu => (hpt u hu).trans (h2 u hu)
          rw [this] at h1; cases h1
        · rw [List.all_eq_true] at h1
          have : rest.all (fun u => !(s u)) = true := List.all_eq_true.mpr fun u hu => (hpt u hu).symm.trans (h1 u hu)
          rw [this] at h2; cases h2
        · rfl
      rw [hrest_eq]; simp
    have hcomp_flag : evalOps comp s flag = s flag := evalOps_preserves_not (fun k => k ≠ flag) comp hcompW s flag (by simp)
    have hne_fl : accStart + rest.length ≠ flag := by simp at hfa; omega
    have hcopy_out : ∀ k, k ≠ flag → evalOps [opCnot (accStart + rest.length) flag] (evalOps comp s) k = evalOps comp s k := fun k hk => by
      simp [evalOp, Function.update_of_ne hk]
    have hb := evalOps_bennett_at (fun k => k = flag) comp [opCnot (accStart + rest.length) flag] s hcompV
      (fun op hop => by simpa using hcompW op hop) hcopy_out
    refine ⟨fun k hk => hb.1 k hk, ?_⟩
    rw [allZeroFlagOps, hb.2 flag rfl, evalOps_cons, evalOps_nil]
    simp [evalOp, Function.update_apply, hcomp_flag, hcomp_eval]

lemma allZeroFlagOps_length (ws : List ℕ) (accStart flag : ℕ) :
    (allZeroFlagOps ws accStart flag).length ≤ 4 * ws.length + 1 := by
  cases ws with
  | nil => simp [allZeroFlagOps]
  | cons w rest =>
    have hloop : ∀ idx (l : List ℕ), (allZeroLoop accStart idx l).length = l.length := fun idx l => by
      induction l generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [allZeroLoop, ih]
    simp [allZeroFlagOps, allZeroInner, hloop]
    omega

def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBits bs

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x ++ b x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair ha hb)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    {a : α → β} {b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x :: b x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair ha hb)

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

lemma poly_comp_fst {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    {f : α → γ} (hf : Automatic.Poly f) : Automatic.Poly (fun x : α × β => f x.1) :=
  Automatic.Poly.comp hf Automatic.Poly.fst

lemma decodeBits_eq_foldl (bs : List Bool) :
    decodeBits bs = bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> ring

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr decodeBits (fun bs => (decodeBits_eq_foldl bs).symm)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0

def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0

def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)

def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))

lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)

lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp; omega
  omega

def fuelTake (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((fuelTake fuel n).map (fun _ => true)) ++ [false]

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel
  exact poly_append_comp (Automatic.Poly.list_map (Automatic.Poly.const true) poly_fuelTake) (Automatic.Poly.const [false])

lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩

lemma poly_encRawInstrFuel : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel
  have hF : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hg1 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h12 := poly_append_comp (poly_encNatFuel_comp hF hg1) (poly_encNatFuel_comp hF hg21)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (poly_append_comp h12 (poly_encNatFuel_comp hF hg22)) h12

lemma poly_encRawLayerFuel : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel
  have hF : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hgs : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2) := Automatic.Poly.snd
  have hlen : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.length) :=
    Automatic.Poly.comp Automatic.Poly.list_length hgs
  have hmap : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.flatMap (encRawInstrFuel p.1)) :=
    Automatic.Poly.list_flatMap
      (Automatic.Poly.comp poly_encRawInstrFuel
        (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
      hgs
  exact poly_append_comp (poly_encNatFuel_comp hF hlen) hmap

lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ}
    {gs : α → List (ℕ × ℕ × ℕ)} (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hgs with ⟨Pgs⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pgs).comp Pe).congr _ (fun _ => rfl)⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) : encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel fuelTake encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by apply List.ext_getElem <;> simp
  rw [hrep]

def toRawInstr {n : ℕ} : Instr n → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4, encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]; rw [encNatFuel_eq hc, List.flatMap_map]; congr 1
  induction c with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g, ih (by simp at hc; omega)]

def rawCcx3 : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0), (2, 2, 0),
   (4, 0, 2), (2, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0),
   (2, 2, 0), (4, 0, 2), (2, 2, 0), (0, 2, 0), (2, 1, 0), (4, 0, 1),
   (2, 0, 0), (1, 1, 0), (1, 1, 0), (1, 1, 0), (2, 1, 0), (4, 0, 1)]

def rawCcx (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  rawCcx3.map (fun g =>
    (g.1, if g.2.1 = 0 then a else if g.2.1 = 1 then b else c,
     if g.1 = 4 then (if g.2.2 = 0 then a else if g.2.2 = 1 then b else c) else 0))

lemma poly_rawCcx_pair : Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawCcx p.1 p.2.1 p.2.2) := by
  unfold rawCcx
  have ha : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst
  have hb : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hc : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hg1 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hs1 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 0)) ha
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 1)) hb hc)
  have hs2 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 0)) ha
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 1)) hb hc))
    (Automatic.Poly.const 0)
  exact Automatic.Poly.list_map (Automatic.Poly.pair hg1 (Automatic.Poly.pair hs1 hs2)) (Automatic.Poly.const rawCcx3)

lemma poly_rawCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawCcx (a x) (b x) (c x)) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩; rcases poly_rawCcx_pair with ⟨Pr⟩
  exact ⟨((Pa.fanout (Pb.fanout Pc)).comp Pr).congr _ (fun _ => rfl)⟩

def rawExpandOp (op : Op) : List (ℕ × ℕ × ℕ) :=
  if op.1 = 0 then [(3, op.2.1, 0)]
  else if op.1 = 1 then [(4, op.2.1, op.2.2.1)]
  else if op.1 = 2 then rawCcx op.2.1 op.2.2.1 op.2.2.2
  else []

def rawCompileOps (ops : List Op) : List (ℕ × ℕ × ℕ) := ops.flatMap rawExpandOp

lemma poly_rawExpandOp : Automatic.Poly rawExpandOp := by
  unfold rawExpandOp
  have h0 : Automatic.Poly (fun op : Op => op.1) := Automatic.Poly.fst
  have h1 : Automatic.Poly (fun op : Op => op.2.1) := Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have h2 : Automatic.Poly (fun op : Op => op.2.2.1) := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h3 : Automatic.Poly (fun op : Op => op.2.2.2) := Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 0))
    (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 3) (Automatic.Poly.pair h1 (Automatic.Poly.const 0))) (Automatic.Poly.const []))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 1))
      (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 4) (Automatic.Poly.pair h1 h2)) (Automatic.Poly.const []))
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 2))
        (poly_rawCcx_comp h1 h2 h3) (Automatic.Poly.const [])))

lemma poly_rawCompileOps_comp {α : Type} [Automatic.Coding α] {ops : α → List Op} (hops : Automatic.Poly ops) :
    Automatic.Poly (fun x => rawCompileOps (ops x)) := by
  have hraw : Automatic.Poly rawCompileOps :=
    Automatic.Poly.list_flatMap (Automatic.Poly.comp poly_rawExpandOp Automatic.Poly.snd) Automatic.Poly.identity
  rcases hops with ⟨Po⟩; rcases hraw with ⟨Pc⟩
  exact ⟨(Po.comp Pc).congr _ (fun _ => rfl)⟩

lemma expandOp_toRawInstr {W : ℕ} (op : Op) (hv : ValidOp W op) :
    (expandOp W op).map toRawInstr = rawExpandOp op := by
  by_cases h0 : op.1 = 0
  · have hlt : op.2.1 < W := by simpa [ValidOp, h0] using hv
    simp [expandOp, rawExpandOp, h0, hlt, toRawInstr]
  · by_cases h1 : op.1 = 1
    · rcases hv with ⟨h0', _⟩ | ⟨_, ha, hb, hne⟩ | ⟨h2', _⟩
      · exact absurd h0' h0
      · simp [expandOp, rawExpandOp, h0, h1, ha, hb, hne, toRawInstr]
      · omega
    · rcases hv with ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
      · exact absurd h0' h0
      · exact absurd h1' h1
      · simp [expandOp, rawExpandOp, h0, h1, h2, ha, hb, hc, h12, h13, h23,
          mapCirc, ccx3, ccx3Mid, tdg, rawCcx, rawCcx3, wire3, toRawInstr, mapInstr]
        repeat (first | exact rfl | constructor)

lemma compileOps_toRawInstr {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    (compileOps W ops).map toRawInstr = rawCompileOps ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [compileOps, rawCompileOps, List.flatMap_cons, List.map_append]
    dsimp only [compileOps] at ih
    rw [expandOp_toRawInstr op (hv op List.mem_cons_self),
      ih (fun g hg => hv g (List.mem_cons_of_mem op hg))]
    rfl

-- Poly combinators directly on Op builders

lemma poly_rangeFuel_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => rangeFuel (fuel x) (n x)) :=
  Automatic.Poly.list_filter (f := fun x i => decide (i < n x))
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (poly_comp_fst hn)) hf

lemma poly_opX_comp {α : Type} [Automatic.Coding α] {i : α → ℕ} (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => opX (i x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 0)
    (Automatic.Poly.pair hi (Automatic.Poly.pair (Automatic.Poly.const 0) (Automatic.Poly.const 0)))

lemma poly_opCnot_comp {α : Type} [Automatic.Coding α] {c t : α → ℕ} (hc : Automatic.Poly c) (ht : Automatic.Poly t) :
    Automatic.Poly (fun x => opCnot (c x) (t x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 1)
    (Automatic.Poly.pair hc (Automatic.Poly.pair ht (Automatic.Poly.const 0)))

lemma poly_opCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => opCcx (a x) (b x) (c x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 2) (Automatic.Poly.pair ha (Automatic.Poly.pair hb hc))

lemma poly_swapRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => swapRangeOps (fuel x) (a x) (b x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hbi)
      (poly_cons_comp (poly_opCnot_comp hbi hai)
        (poly_cons_comp (poly_opCnot_comp hai hbi) (Automatic.Poly.const []))))
    (poly_rangeFuel_comp hf hl)

def allZeroInnerRaw (ws : List ℕ) (accStart : ℕ) : List Op :=
  if ws.length = 0 then []
  else
    ws.map opX ++ [opCnot (ws.head?.getD 0) accStart] ++
    ((List.range ws.length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart + (i - 1)) (ws[i]?.getD 0) (accStart + i))

def allZeroFlagOpsRaw (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  if ws.length = 0 then [opX flag]
  else
    let comp := allZeroInnerRaw ws accStart
    comp ++ [opCnot (accStart + (ws.length - 1)) flag] ++ comp.reverse

lemma allZeroLoop_eq_range (accStart idx : ℕ) (rest : List ℕ) :
    allZeroLoop accStart idx rest =
      (List.range rest.length).map (fun j => opCcx (accStart + idx + j) (rest[j]?.getD 0) (accStart + idx + j + 1)) := by
  induction rest generalizing idx with
  | nil => rfl
  | cons w ws ih =>
    simp only [allZeroLoop, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    rw [ih (idx + 1)]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def, Nat.succ_eq_add_one, List.getElem?_cons_succ, show accStart + (idx + 1) + j = accStart + idx + (j + 1) by omega]

lemma allZeroFlagOpsRaw_eq (ws : List ℕ) (accStart flag : ℕ) :
    allZeroFlagOpsRaw ws accStart flag = allZeroFlagOps ws accStart flag := by
  cases ws with
  | nil => simp [allZeroFlagOpsRaw, allZeroFlagOps]
  | cons w rest =>
    have hcomp : allZeroInnerRaw (w :: rest) accStart = allZeroInner (w :: rest) accStart := by
      unfold allZeroInnerRaw allZeroInner
      rw [if_neg (by simp)]
      congr 1
      have hr : (List.range (rest.length + 1)).filter (fun i => decide (1 ≤ i)) =
          (List.range rest.length).map (· + 1) := by
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [decide_eq_false (by omega : ¬ 1 ≤ 0), Bool.false_eq_true, ↓reduceIte, List.filter_map,
          Function.comp_def]
        have htr : (List.range rest.length).filter (fun i => decide (1 ≤ i + 1)) = List.range rest.length := by
          rw [List.filter_eq_self]; intro i _; simp
        rw [htr]
      rw [List.length_cons, hr, List.map_map, allZeroLoop_eq_range accStart 0 rest]
      refine List.map_congr_left fun j _ => ?_
      simp [Function.comp, Nat.add_assoc]
    simp only [allZeroFlagOpsRaw, allZeroFlagOps, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, hcomp]
    simp

lemma poly_allZeroFlagOpsRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOpsRaw (ws x) (accStart x) (flag x)) := by
  have hlen : Automatic.Poly (fun x => (ws x).length) := Automatic.Poly.comp Automatic.Poly.list_length hws
  have hmapX : Automatic.Poly (fun x => (ws x).map opX) :=
    Automatic.Poly.list_map (poly_opX_comp Automatic.Poly.snd) hws
  have hhead : Automatic.Poly (fun x => (ws x).head?.getD 0) :=
    Automatic.Poly.list_head_comp 0 hws
  have hloop : Automatic.Poly (fun x => ((List.range (ws x).length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart x + (i - 1)) ((ws x)[i]?.getD 0) (accStart x + i))) :=
    Automatic.Poly.list_map
      (poly_opCcx_comp
        (poly_natAdd_comp (poly_comp_fst hacc) (poly_natSub_comp Automatic.Poly.snd (Automatic.Poly.const 1)))
        (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hws) Automatic.Poly.snd)
        (poly_natAdd_comp (poly_comp_fst hacc) Automatic.Poly.snd))
      (Automatic.Poly.list_filter (f := fun _ i => decide (1 ≤ i))
        (Automatic.Poly.nat_le_comp (Automatic.Poly.const 1) Automatic.Poly.snd)
        (poly_list_indices_comp hws))
  have hinner : Automatic.Poly (fun x => allZeroInnerRaw (ws x) (accStart x)) :=
    Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
      (Automatic.Poly.const [])
      (poly_append_comp (poly_append_comp hmapX (poly_cons_comp (poly_opCnot_comp hhead hacc) (Automatic.Poly.const []))) hloop)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
    (poly_cons_comp (poly_opX_comp hflag) (Automatic.Poly.const []))
    (poly_append_comp
      (poly_append_comp hinner
        (poly_cons_comp
          (poly_opCnot_comp (poly_natAdd_comp hacc (poly_natSub_comp hlen (Automatic.Poly.const 1))) hflag)
          (Automatic.Poly.const [])))
      (poly_listReverse_comp hinner))

lemma poly_allZeroFlagOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOps (ws x) (accStart x) (flag x)) := by
  rcases poly_allZeroFlagOpsRaw_comp hws hacc hflag with ⟨P⟩
  exact ⟨P.congr _ fun x => allZeroFlagOpsRaw_eq (ws x) (accStart x) (flag x)⟩
end FieldLogWires

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.FieldLog QAlgorithms QAlgorithms.Complexity
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace FieldLogWires
def allW (m w : ℕ) := 4*m+2*w+8
def moveOps (fuel : List ℕ) (m : ℕ) :=
  swapRangeOps fuel 0 (m+1) m ++ swapRangeOps fuel (m+1) 1 m
def inputOps (fuel : List ℕ) (m : ℕ) :=
  moveOps fuel m ++ allZeroFlagOps ((rangeFuel fuel m).map (1+·)) (2*m+1) 0 ++ [opX 0]
def outputOps (fuel : List ℕ) (m w : ℕ) := swapRangeOps fuel w (m+1) w

theorem move_action {F m : ℕ} (hm : m ≤ F) (s : ℕ → Bool) (hs : ∀ j, m≤j → s j=false)
    (k : ℕ) : evalOps (moveOps (List.range F) m) s k = if k=0 then false else s (k-1) := by
  rw [moveOps,evalOps_append,swapRangeOps_eval hm (Or.inr (by omega))]
  simp_rw [swapRangeOps_eval (a := 0) (b := m+1) hm (Or.inl (by omega))]
  split_ifs <;> first | rfl | solve | simp_all only [Nat.zero_add,Nat.sub_zero] <;>
    first | exact hs _ (by omega) | exact (hs _ (by omega)).symm |
      rw [hs _ (by omega),hs _ (by omega)] | congr 1 <;> omega | omega

theorem input_valid {F m w : ℕ} (hm : m ≤ F) : ∀ op ∈ inputOps (List.range F) m, ValidOp (allW m w) op := by
  intro op hop
  simp only [inputOps,moveOps,rangeFuel_eq_range hm,List.mem_append,List.mem_singleton] at hop
  rcases hop with ((h|h)|h)|rfl
  · exact swapRangeOps_valid hm (by unfold allW; omega) (by unfold allW; omega) (.inl (by omega)) op h
  · exact swapRangeOps_valid hm (by unfold allW; omega) (by unfold allW; omega) (.inr (by omega)) op h
  · apply allZeroFlagOps_valid _ _ _ _ _ _ _ _ _ op h
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
      have hlt := List.mem_range.mp hi
      unfold allW
      omega
    · simp [allW]; omega
    · unfold allW; omega
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
      have hlt := List.mem_range.mp hi
      exact Or.inl (by omega)
    · simp
    · exact .inl (by omega)
  · exact .inl ⟨rfl,by change 0<4*m+2*w+8; omega⟩

theorem output_valid {F m w : ℕ} (hw : w≤F) (hwidth : w+w ≤ m) :
    ∀ op ∈ outputOps (List.range F) m w, ValidOp (allW m w) op :=
  swapRangeOps_valid hw (by unfold allW; omega) (by unfold allW; omega) (.inl (by omega))

theorem input_action {F m w : ℕ} (hm : m ≤ F) (s : ℕ → Bool) (hs : ∀ j, m≤j → s j=false) (k : ℕ) :
    evalOps (inputOps (List.range F) m) s k =
      if k=0 then !(decide (∀ i < m, s i=false)) else s (k-1) := by
  let mid := evalOps (moveOps (List.range F) m) s
  let ws := (List.range m).map (1+·)
  have hwmem {j : ℕ} (h : j ∈ ws) : 1 ≤ j ∧ j < m+1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hi
    omega
  have hz := allZeroFlagOps_eval (W := allW m w) ws
    (List.Nodup.map (by intro a b h; dsimp at h; omega) List.nodup_range) (2*m+1) 0
    (fun j hj => by have := hwmem hj; unfold allW; omega)
    (by simp [ws,allW]; omega) (by unfold allW; omega)
    (fun j hj => .inl (by have := hwmem hj; omega)) (fun h => by have := hwmem h; omega)
    (.inl (by omega)) mid (by
      intro j _
      rw [show mid _ = _ from move_action hm s hs _]
      rw [if_neg (by omega)]
      exact hs _ (by omega))
  have hsum : (ws.all fun i => !(mid i)) = decide (∀ i < m, s i=false) := by
    apply Bool.eq_iff_iff.mpr
    simp only [ws,List.all_eq_true,List.mem_map,List.mem_range,Bool.not_eq_true',decide_eq_true_eq]
    constructor
    · intro h i hi
      have h0 := h (1+i) ⟨i,hi,rfl⟩
      rw [show mid _ = _ from move_action hm s hs _] at h0
      simpa using h0
    · intro h j hj
      obtain ⟨i,hi,rfl⟩ := hj
      rw [show mid _ = _ from move_action hm s hs _]
      simpa using h i hi
  have hz0 : mid 0 = false := by simp [mid,move_action hm s hs]
  rw [inputOps,rangeFuel_eq_range hm,evalOps_append,evalOps_cons,evalOps_nil,evalOps_append]
  change evalOp (opX 0) (evalOps (allZeroFlagOps ws (2*m+1) 0) mid) k = _
  by_cases hk : k=0
  · subst k
    simp [evalOp,opX,hz.2,hz0,hsum]
  · simp [evalOp,opX,Function.update_of_ne hk,hk,hz.1 k hk,mid,move_action hm s hs]

theorem swap_length {F a b l : ℕ} (hl : l ≤ F) :
    (swapRangeOps (List.range F) a b l).length = 3*l := by
  simp [swapRangeOps,rangeFuel_eq_range hl,List.length_flatMap]
  omega

theorem input_size {F m : ℕ} (hm : m ≤ F) : (inputOps (List.range F) m).length ≤ 10*m+2 := by
  have h := allZeroFlagOps_length (((List.range m).map (1+·))) (2*m+1) 0
  simp only [List.length_map,List.length_range] at h
  simp [inputOps,moveOps,swap_length hm,rangeFuel_eq_range hm]
  omega
end FieldLogWires

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.FieldLog QAlgorithms QAlgorithms.Complexity
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace FieldLogWires

private def widthBits (xs : Str) := (qRaw xs * qRaw xs - 1).bits
private def slots (xs : Str) := ((true::true::xs).flatMap (fun _ => widthBits xs)) ++ [false,false,false,false]
def fuel (xs : Str) := List.range (((slots xs).flatMap (fun _ => List.range 384)).length)
def budget (xs : Str) := ((slots xs).flatMap (fun _ => List.range 384)).length

private theorem flat_len {α β : Type} (l : List α) (r : List β) :
    (l.flatMap (fun _ => r)).length = l.length*r.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_mul,Nat.add_comm]

private theorem fuel_poly : Automatic.Poly fuel := by
  have hbits : Automatic.Poly widthBits := poly_natBits_comp
    (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1))
  have hslots : Automatic.Poly slots := by
    apply poly_append_comp _ (Automatic.Poly.const _)
    exact Automatic.Poly.list_flatMap (hbits.comp Automatic.Poly.fst)
      (poly_cons_comp (Automatic.Poly.const true) (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity))
  exact poly_list_indices_comp (Automatic.Poly.list_flatMap (Automatic.Poly.const (List.range 384)) hslots)

theorem budget_bound (D : FieldData) (k : ℕ) :
    384*((D.r+1)*D.labW+D.labW+4) ≤ budget (D.encData ++ encNat k) := by
  simp only [budget,slots,List.length_append,flat_len,List.length_range,List.length_cons,List.length_nil]
  have hlen : (widthBits (D.encData ++ encNat k)).length = D.labW := labWRaw_encData D k
  rw [hlen]
  have hr := encData_length_ge_r D
  have hm := Nat.mul_le_mul_right D.labW (show D.r+2 ≤ (D.encData.length + (encNat k).length)+1+1 by omega)
  nlinarith only [hm]

private def rawTag (xs : Str) := (rRaw xs + 1)*labWRaw xs
private theorem rawTag_poly : Automatic.Poly rawTag :=
  poly_natMul_comp (poly_natAdd_comp poly_rRaw (Automatic.Poly.const 1)) poly_labWRaw
private theorem rawTag_eq (D : FieldData) (k : ℕ) :
    rawTag (D.encData ++ encNat k) = (D.r+1)*D.labW := by
  rw [rawTag,rRaw_encData,labWRaw_encData]

private theorem rawMove_poly :
    Automatic.Poly (fun xs => moveOps (fuel xs) (rawTag xs)) := by
  let t := rawTag_poly
  have hs := poly_natAdd_comp t (Automatic.Poly.const 1)
  exact poly_append_comp (poly_swapRangeOps_comp fuel_poly (Automatic.Poly.const 0) hs t)
    (poly_swapRangeOps_comp fuel_poly hs (Automatic.Poly.const 1) t)

private theorem rawInput_poly :
    Automatic.Poly (fun xs => inputOps (fuel xs) (rawTag xs)) := by
  have hws : Automatic.Poly (fun xs => (rangeFuel (fuel xs) (rawTag xs)).map (1+·)) :=
    Automatic.Poly.list_map (poly_natAdd_comp (Automatic.Poly.const 1) Automatic.Poly.snd)
      (poly_rangeFuel_comp fuel_poly rawTag_poly)
  exact poly_append_comp (poly_append_comp rawMove_poly (poly_allZeroFlagOps_comp hws
    (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) rawTag_poly) (Automatic.Poly.const 1))
    (Automatic.Poly.const 0))) (Automatic.Poly.const [opX 0])

def net (input : Bool) (F : List ℕ) (m w : ℕ) :=
  if input then inputOps F m else outputOps F m w
private theorem net_poly (b : Bool) :
    Automatic.Poly (fun xs => net b (fuel xs) (rawTag xs) (labWRaw xs)) := by
  cases b
  · exact poly_swapRangeOps_comp fuel_poly poly_labWRaw
      (poly_natAdd_comp rawTag_poly (Automatic.Poly.const 1)) poly_labWRaw
  · exact rawInput_poly

private theorem fullW_poly : Automatic.Poly (fun xs => allW (rawTag xs) (labWRaw xs)) :=
  poly_natAdd_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 4) rawTag_poly)
    (poly_natMul_comp (Automatic.Poly.const 2) poly_labWRaw)) (Automatic.Poly.const 8)

def printer (b : Bool) (xs : Str) : Str :=
  encNatFuel (fuel xs) (allW (rawTag xs) (labWRaw xs)) ++
    encRawLayerFuel (fuel xs) (rawCompileOps (net b (fuel xs) (rawTag xs) (labWRaw xs)))

theorem printer_poly (b : Bool) : PolyTimeComputable (printer b) := by
  have h : Automatic.Poly (printer b) := poly_append_comp (poly_encNatFuel_comp fuel_poly fullW_poly)
    (poly_encRawLayerFuel_comp fuel_poly (poly_rawCompileOps_comp (net_poly b)))
  obtain ⟨p⟩ := h
  exact ⟨((BooleanLists.packProgram.comp p).comp BooleanLists.unpackProgram).stock⟩

theorem net_valid {F m w : ℕ} (b : Bool) (hm : m ≤ F) (hw : w+w ≤ m) :
    ∀ op ∈ net b (List.range F) m w, ValidOp (allW m w) op := by
  cases b
  · exact output_valid (by omega) hw
  · exact input_valid hm

theorem net_length {F m w : ℕ} (b : Bool) (hm : m ≤ F) (hw : w+w ≤ m) :
    (compileOps (allW m w) (net b (List.range F) m w)).length ≤ 240*m+48 := by
  apply (compileOps_length_le ..).trans
  cases b
  · change 24 * (swapRangeOps _ _ _ _).length ≤ _
    rw [swap_length (by omega : w ≤ F)]
    omega
  · change 24 * (inputOps _ m).length ≤ _
    have hs := input_size hm
    omega

theorem two_words_fit (D : FieldData) : D.labW+D.labW ≤ (D.r+1)*D.labW := by
  have hw := Nat.mul_le_mul_right D.labW (show 2 ≤ D.r+1 by have := D.hr; omega)
  omega

def circuit (b : Bool) (D : FieldData) (k : ℕ) :=
  compileOps (allW ((D.r+1)*D.labW) D.labW)
    (net b (fuel (D.encData ++ encNat k)) ((D.r+1)*D.labW) D.labW)

theorem printer_eq (b : Bool) (D : FieldData) (k : ℕ) :
    printer b (D.encData++encNat k) = encNat (allW ((D.r+1)*D.labW) D.labW) ++ encLayer (circuit b D k) := by
  let F := budget (D.encData++encNat k)
  let m := (D.r+1)*D.labW
  let w := D.labW
  have hb : 384*(m+w+4) ≤ F := budget_bound D k
  have hv := net_valid b (by omega : m ≤ F) (two_words_fit D)
  have hl := net_length b (by omega : m ≤ F) (two_words_fit D)
  rw [printer,rawTag_eq,labWRaw_encData]
  change encNatFuel (List.range F) (allW m w) ++
    encRawLayerFuel (List.range F) (rawCompileOps (net b (List.range F) m w)) = _
  rw [encNatFuel_eq (by unfold allW; omega), ← compileOps_toRawInstr _ hv,
    encRawLayerFuel_eq (by omega) (by unfold allW; omega) _ (by omega)]
  rfl

theorem gate_bound (b : Bool) (D : FieldData) (k : ℕ) :
    (circuit b D k).length ≤ 1024*(Nat.log 2 D.q + k + 2)^1024 := by
  let L := Nat.log 2 D.q + k + 2
  have h1 : 1 ≤ L := by dsimp [L]; omega
  have hr : D.r ≤ Nat.log 2 D.q := by
    apply (Nat.le_log_iff_pow_le (by decide) (by have := D.one_lt_q; omega)).mpr
    exact Nat.pow_le_pow_left D.hp.two_le D.r
  have hw : D.labW ≤ 2*L := by
    unfold FieldData.labW
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have hq := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.q).le
    calc D.q ^ 2 ≤ (2^(Nat.log 2 D.q+1))^2 := Nat.pow_le_pow_left hq 2
      _ = 2^(2*(Nat.log 2 D.q+1)) := by rw [← pow_mul]; ring_nf
      _ ≤ 2^(2*L) := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  have hm := Nat.mul_le_mul (show D.r+1 ≤ L by dsimp [L]; omega) hw
  have hb := budget_bound D k
  have hl := net_length b (by omega : (D.r+1)*D.labW ≤ budget (D.encData++encNat k)) (two_words_fit D)
  apply hl.trans
  have hpow : L^2 ≤ L^1024 := Nat.pow_le_pow_right h1 (by decide)
  change 240*((D.r+1)*D.labW)+48 ≤ 1024*L^1024
  have hsq := Nat.one_le_pow 2 L h1
  nlinarith only [hpow,hm,hsq]

end FieldLogWires

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.FieldLog QAlgorithms QAlgorithms.Complexity
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace FieldLogWires

abbrev tagW (D : FieldData) := (D.r+1)*D.labW

private theorem digit_zero (D : FieldData) (j : ℕ) : D.digit 0 j = 0 := by
  simp [FieldData.digit]

private theorem wpos (D : FieldData) : 0 < D.labW := by
  have hp : D.q^2 ≤ 2^D.labW := Nat.le_pow_clog (by decide) _
  have hq := D.one_lt_q
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, pow_zero] at hp
  nlinarith

theorem stream_pad {m n : ℕ} (hm : m≤n) (q : Qubits m) : toInf (padTo n q) = toInf q := by
  funext k
  by_cases hk : k < m
  · simp [toInf,padTo,hk,hk.trans_le hm]
  · by_cases hi : k < n <;> simp [toInf,padTo,hk,hi]

theorem stream_append {m n : ℕ} (u : Qubits m) (v : Qubits n) (k : ℕ) :
    toInf (Fin.append u v) k = if k < m then toInf u k else toInf v (k-m) := by
  by_cases ha : k < m
  · rw [if_pos ha]
    have hbig : k < m+n := by omega
    simp only [toInf,dif_pos ha,dif_pos hbig]
    exact Fin.append_left _ _ ⟨k,ha⟩
  · rw [if_neg ha]
    by_cases hb : k < m+n
    · have hsm : k-m < n := by omega
      simp only [toInf,dif_pos hb,dif_pos hsm]
      have he : (⟨k,hb⟩ : Fin (m+n)) = Fin.natAdd m ⟨k-m,hsm⟩ := Fin.ext (by dsimp; omega)
      rw [he,Fin.append_right]
    · have hsm : ¬ k-m < n := by omega
      simp [toInf,hb,hsm]

theorem stream_scalar_zero (D : FieldData) (k : ℕ) : toInf (scalarCode D 0) k = false := by
  by_cases h : k<tagW D
  · simp [toInf,scalarCode,tagCode_inl_bit,digit_zero,h]
  · simp [toInf,h]

theorem all_scalar_zero (D : FieldData) (a : D.Fq) :
    (∀ i < tagW D, toInf (scalarCode D a) i = false) ↔ a=0 := by
  constructor
  · intro h
    apply FieldLogAssembly.tagCode_inl_injective D
    funext i
    have h1 := h i.val i.isLt
    have h2 := stream_scalar_zero D i.val
    simpa [toInf,i.isLt,scalarCode] using h1.trans h2.symm
  · rintro rfl k _
    exact stream_scalar_zero D k

theorem source_layout (D : FieldData) (a : D.Fq) (k : ℕ) :
    toInf (routedInputCode D a) k = if k=0 then decide (a ≠ 0) else toInf (scalarCode D a) (k-1) := by
  by_cases ha : a=0
  · subst a
    have he : splitInput D 0 = .inl () := by simp [splitInput]
    rw [routedInputCode,he]
    change toInf (Fin.append (fun _ : Fin 1 => false) (padTo (max 0 (tagW D)) (emptyCode D ()))) k = _
    rw [stream_append,stream_pad (Nat.zero_le _),stream_scalar_zero]
    by_cases h : k=0 <;> simp [toInf,h]
  · simp only [routedInputCode,splitInput,dif_neg ha,sumCode,stream_append,unitCode,Units.val_mk0]
    rw [stream_pad (le_max_right _ _)]
    by_cases h : k=0
    · simp [h,toInf,ha]
    · simp [h,show ¬ k<1 by omega]

theorem erased_layout (D : FieldData) (d : D.Lab) (k : ℕ) :
    toInf (clearedExponentCode D d) k =
      if k < tagW D then false else toInf (exponentCode D d) (k-tagW D) := by
  simp [clearedExponentCode,appendCode,stream_append,stream_scalar_zero]

theorem read_input_layout (D : FieldData) (c : Option D.Lab) (k : ℕ) :
    toInf (routedOutputCode D c) k = if k=0 then c.isSome else
      match c with
      | none => false
      | some d => if k < tagW D+1 then false else toInf (exponentCode D d) (k-(tagW D+1)) := by
  cases c with
  | none =>
    simp only [routedOutputCode,splitOutput,sumCode,stream_append,stream_pad (Nat.zero_le _)]
    by_cases h : k=0 <;> simp [emptyCode,toInf,h]
  | some d =>
    simp only [routedOutputCode,splitOutput,sumCode,stream_append,stream_pad (le_max_right _ _),erased_layout]
    by_cases h : k=0
    · simp [h,toInf]
    · rw [if_neg h,if_neg (by omega : ¬ k<1)]
      by_cases h2 : k < tagW D+1
      · simp [h2,show k-1<tagW D by omega]
      · simp [h2,show ¬k-1<tagW D by omega,show k-1-tagW D=k-(tagW D+1) by omega]

theorem read_output_some (D : FieldData) (d : D.Lab) (k : ℕ) :
    toInf (D.tagCode (.inr d)) k = if k=0 then true else
      if D.labW ≤ k ∧ k < D.labW+D.labW then toInf (exponentCode D d) (k-D.labW) else false := by
  let w := D.labW
  have hp : 0<w := wpos D
  have hfull : w+w ≤ tagW D := by
    have hr := D.hr
    change w+w ≤ (D.r+1)*w
    have h := Nat.mul_le_mul_right w (show 2 ≤ D.r+1 by omega)
    omega
  by_cases hk : k<tagW D
  · simp only [toInf,dif_pos hk,FieldData.tagCode,packNat]
    by_cases h0 : k=0
    · subst k
      simp
    · rw [if_neg h0]
      by_cases h1 : k<w
      · rw [if_neg (by omega : ¬(D.labW ≤ k ∧ k < D.labW+D.labW))]
        have hh : k < D.labW := h1
        simp only [Nat.div_eq_of_lt hh,Nat.mod_eq_of_lt hh,if_pos rfl]
        exact Bool.eq_false_iff.mpr (fun h => h0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
      · by_cases h2 : k<w+w
        · have ht : w ≤ k := by omega
          have hdiv : k/w=1 := by apply (Nat.div_eq_iff hp).mpr; omega
          have hmod : k%w=k-w := by have hh := Nat.mod_add_div k w; rw [hdiv,mul_one] at hh; omega
          simp [show D.labW ≤ k ∧ k < D.labW+D.labW from ⟨ht,h2⟩,hdiv,hmod,exponentCode,zmodCode,
            show k-w<w by omega,w]
        · have hge : 2 ≤ k/w := (Nat.le_div_iff_mul_le hp).mpr (by omega)
          simp [show ¬(D.labW ≤ k ∧ k<D.labW+D.labW) by omega, show k/w≠0 by omega,show k/w≠1 by omega,w]
  · have h0 : k≠0 := by omega
    simp [toInf,hk,h0,show ¬(D.labW≤k ∧ k<D.labW+D.labW) by omega]

end FieldLogWires

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.FieldLog QAlgorithms QAlgorithms.Complexity
namespace FieldLogWires

private theorem gate_family {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {u v : FieldData → ℕ} (cin : ∀ D, X D → Qubits (u D)) (cout : ∀ D, X D → Qubits (v D))
    (b : Bool)
    (hu : ∀ D, u D ≤ allW (tagW D) D.labW) (hv : ∀ D, v D ≤ allW (tagW D) D.labW)
    (ha : ∀ D (F : ℕ), tagW D ≤ F → ∀ x j,
      evalOps (net b (List.range F) (tagW D) D.labW) (toInf (cin D x)) j = toInf (cout D x) j) :
    UniformlyImplementsOn (fun _ => True) cin cout (fun _ => 1) := by
  apply uniformlyImplementsOn_eq (Φ := fun D => permMat (@id (X D))) ?_ (by
    intro D _
    ext i j
    simp [permMat,Matrix.one_apply])
  refine ⟨fun D _ => allW (tagW D) D.labW, circuit b, printer b, 1024,
    printer_poly b,fun D _ => printer_eq b D,fun D _ => gate_bound b D,?_⟩
  intro D _ k
  have hF := budget_bound D k
  have hm : tagW D ≤ budget (D.encData++encNat k) := by dsimp [tagW]; omega
  refine ⟨hu D,hv D,?_⟩
  apply implements_of_act_ket_perm _ _ _ _ _ (by positivity)
  intro x
  change act (circUnitary (compileOps (allW (tagW D) D.labW) (net b (List.range (budget (D.encData++encNat k))) (tagW D) D.labW))) (ket _) = ket _
  rw [circUnitary_compileOps _ (net_valid b hm (two_words_fit D)),act_permMat]
  congr 1
  funext i
  change evalOps _ (toInf (padTo _ (cin D x))) i.val = _
  rw [stream_pad (hu D)]
  exact ha D _ hm x i.val

theorem classify : UniformlyImplementsOn (fun _ => True) scalarCode routedInputCode (fun _ => 1) := by
  apply gate_family _ _ true
  · intro D
    change tagW D ≤ allW (tagW D) D.labW
    unfold allW; omega
  · intro D
    change 1+max 0 (tagW D) ≤ allW (tagW D) D.labW
    unfold allW; omega
  · intro D F hm a j
    rw [source_layout]
    change evalOps (inputOps _ _) _ _ = _
    rw [input_action (w := D.labW) hm _ (fun k hk => by simp [toInf,show ¬k < tagW D by omega])]
    have he := all_scalar_zero D a
    have hf : (!(decide (∀ i < tagW D, toInf (scalarCode D a) i = false))) = decide (a≠0) := by
      by_cases h : a=0
      · rw [decide_eq_true (he.mpr h),decide_eq_false (fun hn => hn h)]; rfl
      · rw [decide_eq_false (fun hz => h (he.mp hz)),decide_eq_true h]; rfl
    rw [hf]

private theorem swap_payload {m w : ℕ} (hw : 0 < w) (hw2 : w+w ≤ m) (payload : ℕ → Bool)
    (hbits : ∀ i, w ≤ i → payload i = false) (k : ℕ) :
    let z := fun j => if j=0 then true else if j < m+1 then false else payload (j-(m+1))
    (if w ≤ k ∧ k < w+w then z (m+1+(k-w))
     else if m+1≤k ∧ k < m+1+w then z (w+(k-(m+1))) else z k) =
    (if k=0 then true else if w ≤ k ∧ k < w+w then payload (k-w) else false) := by
  dsimp only
  split_ifs <;> first | rfl | omega | exact hbits _ (by omega) | congr 1 <;> omega

theorem read : UniformlyImplementsOn (fun _ => True) routedOutputCode (fun D c => D.tagCode (D.xEmb c))
    (fun _ => 1) := by
  apply gate_family _ _ false
  · intro D
    change 1+max 0 (tagW D + D.labW) ≤ allW (tagW D) D.labW
    unfold allW; omega
  · intro D
    change tagW D ≤ allW (tagW D) D.labW
    unfold allW; omega
  · intro D F hm c j
    have fit := two_words_fit D
    change D.labW+D.labW ≤ tagW D at fit
    change evalOps (swapRangeOps _ _ _ _) _ _ = _
    rw [swapRangeOps_eval (by omega : D.labW ≤ F) (Or.inl (by omega))]
    simp_rw [read_input_layout]
    cases c with
    | none =>
      change _ = toInf (scalarCode D 0) j
      rw [stream_scalar_zero]
      simp
    | some d =>
      change _ = toInf (D.tagCode (.inr d)) j
      rw [read_output_some]
      have hw : 0 < D.labW := by
        have hq := D.one_lt_q
        have h : D.q^2 ≤ 2^D.labW := Nat.le_pow_clog (by decide) _
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn, pow_zero] at h
        nlinarith
      exact swap_payload hw fit (toInf (exponentCode D d)) (fun i hi => by simp [toInf,show ¬i<D.labW by omega]) j
end FieldLogWires

open FieldLogAssembly

theorem solution : UniformlyImplementsOn (fun _ => True) (fun D a => D.tagCode (.inl a))
    (fun D c => D.tagCode (D.xEmb c)) (fun D => phiLog D) := by
  have hsum := uniformlyImplementsOn_sum unit_identity nonzero_log
  have ht := uniformlyImplementsOn_restrict splitInput splitOutput hsum
    (fun D _ => input_inj D) (fun D _ => output_inj D) (by
      intro D _ _ y hy
      obtain ⟨c,h⟩ := output_surj D y
      exact (hy c h).elim)
  have hroute := uniformlyImplementsOn_eq ht (fun D _ => read_matrix D)
  have htmp := uniformlyImplementsOn_seq FieldLogWires.classify hroute (by intro D _ ψ; simp)
  have hfront := uniformlyImplementsOn_eq htmp (fun D _ => Matrix.mul_one _)
  apply uniformlyImplementsOn_eq (uniformlyImplementsOn_seq hfront FieldLogWires.read
    (fun D _ => norm_action_of_iso _ (permMat_iso _ (logField_inj D))))
  intro D _
  rw [Matrix.one_mul,phi_eq]

