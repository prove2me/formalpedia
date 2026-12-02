-- Prove2me | solution 1 for GL2QFT.Circuits.branchOutputProgram_correct
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T10:39:53.523891+00:00
-- url     : https://prove2.me/submissions/6fb8b523-c094-4239-991e-5d7910ac5280

import Definitions.hex_fb.hex_ef.Def_GL2QFT_Circuits_BranchOutputOperands
import Definitions.hex_e8.hex_90.Def_GL2QFT_Circuits_BranchOutputProgram

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
namespace CharacterPhaseMathRL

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

theorem norm_action_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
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


lemma dlog_lt (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.dlog x < D.q - 1 := by
  have hq : 1 < D.q := D.one_lt_q
  have h := exists_pow_gen D hx
  by_contra hge
  push Not at hge
  have hlt : D.dlog x % (D.q - 1) < D.q - 1 := Nat.mod_lt _ (by omega)
  have hpow : D.gen ^ (D.dlog x % (D.q - 1)) = x := by
    have hmod := Nat.div_add_mod (D.dlog x) (D.q - 1)
    have hgen : D.gen ^ (D.q - 1) = 1 := by
      rw [← orderOf_gen D]; exact pow_orderOf_eq_one D.gen
    calc D.gen ^ (D.dlog x % (D.q - 1))
        = (D.gen ^ (D.q - 1)) ^ (D.dlog x / (D.q - 1)) * D.gen ^ (D.dlog x % (D.q - 1)) := by
            rw [hgen, one_pow, one_mul]
      _ = D.gen ^ ((D.q - 1) * (D.dlog x / (D.q - 1)) + D.dlog x % (D.q - 1)) := by
            rw [pow_add, pow_mul]
      _ = D.gen ^ D.dlog x := by rw [hmod]
      _ = x := gen_pow_dlog D hx
  have hmin : Nat.find h ≤ D.dlog x % (D.q - 1) := Nat.find_min' h hpow
  have hd : D.dlog x = Nat.find h := by simp [FieldData.dlog, dif_pos h]
  omega

theorem widthBound : ∃ c : ℕ, ∀ D : FieldData, 2 < D.q →
    D.labW ≤ c * (Nat.log 2 D.q + 2)^c := by
  refine ⟨2,fun D _ => ?_⟩
  have h : D.labW ≤ 2 * (Nat.log 2 D.q + 1) := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hq := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.q).le
    calc D.q ^ 2 ≤ (2 ^ (Nat.log 2 D.q + 1)) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = 2 ^ (2 * (Nat.log 2 D.q + 1)) := by rw [← pow_mul]; ring_nf
  nlinarith

theorem restrict_computation {P : FieldData → Prop} {u : FieldData → ℕ}
    (h : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, f D.encData = encNat (u D)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (u D) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun D _ => he D⟩



namespace Extension
lemma q_sq_sub_one_ne_zero (D : FieldData) : D.q ^ 2 - 1 ≠ 0 := by
  have hq : 1 < D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
  omega

lemma finrank_fq (D : FieldData) : Module.finrank (ZMod D.p) D.Fq = D.r := by
  have h := (AdjoinRoot.powerBasis' D.f_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.f_deg] at h

lemma finrank_fq2 (D : FieldData) : Module.finrank D.Fq D.Fq2 = 2 := by
  have h := (AdjoinRoot.powerBasis' D.F_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.F_deg] at h

lemma card_fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod D.p) (V := D.Fq),
    Nat.card_zmod, finrank_fq, FieldData.q]

lemma natCard_fq (D : FieldData) : Nat.card D.Fq = D.q := by
  rw [← Fintype.card_eq_nat_card, card_fq]

lemma card_fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := D.Fq) (V := D.Fq2),
    natCard_fq, finrank_fq2]

lemma natCard_fq2 (D : FieldData) : Nat.card D.Fq2 = D.q ^ 2 := by
  rw [← Fintype.card_eq_nat_card, card_fq2]

lemma h_ne_zero (D : FieldData) : D.h ≠ 0 := by
  intro hz
  have h1 : orderOf D.h = D.q ^ 2 - 1 := D.h_order
  rw [hz, orderOf_zero] at h1
  have h2 := q_sq_sub_one_ne_zero D
  change (0 : ℕ) = D.q ^ 2 - 1 at h1
  exact h2 h1.symm

lemma exists_h_pow (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) :
    ∃ n : ℕ, D.h ^ n = z := by
  let hu : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
  let zu : D.Fq2ˣ := Units.mk0 z hz
  have hord : orderOf hu = D.q ^ 2 - 1 := by
    rw [← orderOf_units, show (hu : D.Fq2) = D.h from rfl, D.h_order]; rfl
  have hcard : Nat.card D.Fq2ˣ = D.q ^ 2 - 1 := by
    calc Nat.card D.Fq2ˣ = Nat.card D.Fq2 - 1 := by convert Nat.card_units D.Fq2
      _ = D.q ^ 2 - 1 := by rw [natCard_fq2]
  have htop : Subgroup.zpowers hu = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  obtain ⟨k, hk⟩ := htop ▸ Subgroup.mem_top zu
  have hq : 1 < D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
  have hpos : (0 : ℤ) < orderOf hu := by rw [hord]; omega
  let m : ℕ := Int.toNat (k % (orderOf hu : ℤ))
  have hm : (m : ℤ) = k % (orderOf hu : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  refine ⟨m, ?_⟩
  have hn : hu ^ m = zu := by
    rw [← zpow_natCast, hm]
    calc hu ^ (k % (orderOf hu : ℤ))
        = hu ^ (k % (orderOf hu : ℤ)) * (hu ^ (orderOf hu : ℤ)) ^ (k / (orderOf hu : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one hu, one_zpow, mul_one]
      _ = hu ^ (k % (orderOf hu : ℤ) + (orderOf hu : ℤ) * (k / (orderOf hu : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = hu ^ k := by rw [Int.emod_add_mul_ediv]
      _ = zu := hk
  exact congrArg Units.val hn

lemma h_pow_dlog2 (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) : D.h ^ D.dlog2 z = z := by
  have h := exists_h_pow D hz
  simpa [FieldData.dlog2, dif_pos h] using Nat.find_spec h

lemma dlog2_modEq_of_pow (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) {n : ℕ}
    (hn : D.h ^ n = z) : D.dlog2 z ≡ n [MOD (D.q ^ 2 - 1)] := by
  let hu : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
  have hpow : hu ^ D.dlog2 z = hu ^ n := by ext; simp [hu, h_pow_dlog2 D hz, hn]
  have hord : orderOf hu = D.q ^ 2 - 1 := by
    rw [← orderOf_units, show (hu : D.Fq2) = D.h from rfl, D.h_order]; rfl
  rwa [pow_eq_pow_iff_modEq, hord] at hpow

lemma dlog2_lt (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) : D.dlog2 z < D.q ^ 2 - 1 := by
  have hq : 1 < D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
  have h := exists_h_pow D hz
  by_contra hge
  push Not at hge
  have hlt : D.dlog2 z % (D.q ^ 2 - 1) < D.q ^ 2 - 1 := Nat.mod_lt _ (by omega)
  have hpow : D.h ^ (D.dlog2 z % (D.q ^ 2 - 1)) = z := by
    have hmod := Nat.div_add_mod (D.dlog2 z) (D.q ^ 2 - 1)
    have hh : D.h ^ (D.q ^ 2 - 1) = 1 := by
      rw [show D.q ^ 2 - 1 = orderOf D.h from D.h_order.symm]; exact pow_orderOf_eq_one D.h
    calc D.h ^ (D.dlog2 z % (D.q ^ 2 - 1))
        = (D.h ^ (D.q ^ 2 - 1)) ^ (D.dlog2 z / (D.q ^ 2 - 1)) * D.h ^ (D.dlog2 z % (D.q ^ 2 - 1)) := by
            rw [hh, one_pow, one_mul]
      _ = D.h ^ ((D.q ^ 2 - 1) * (D.dlog2 z / (D.q ^ 2 - 1)) + D.dlog2 z % (D.q ^ 2 - 1)) := by
            rw [pow_add, pow_mul]
      _ = D.h ^ D.dlog2 z := by rw [hmod]
      _ = z := h_pow_dlog2 D hz
  have hmin : Nat.find h ≤ D.dlog2 z % (D.q ^ 2 - 1) := Nat.find_min' h hpow
  have hd : D.dlog2 z = Nat.find h := by simp [FieldData.dlog2, dif_pos h]
  omega

def eLog (D : FieldData) (z : D.Fq2) : D.Lab2 := (D.dlog2 z : D.Lab2)
def uGen (D : FieldData) : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
theorem orderOf_gen (D : FieldData) : orderOf D.h = D.q^2-1 := D.h_order
theorem gen_pow_dlogLab (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) : D.h ^ (eLog D z).val = z := by
  rw [eLog,ZMod.val_natCast,Nat.mod_eq_of_lt (dlog2_lt D hz)]
  exact h_pow_dlog2 D hz
theorem eq_dlogLab_of_pow (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) {d : D.Lab2}
    (he : D.h^d.val=z) : d=eLog D z := by
  have hh := (dlog2_modEq_of_pow D hz he).eq_of_lt_of_lt (dlog2_lt D hz) (ZMod.val_lt d)
  rw [eLog,hh,ZMod.natCast_zmod_val]

end Extension
theorem digit_bound (D : FieldData) (a : D.Fq) (j : ℕ) : D.digit a j < 2^D.labW := by
  have h := ZMod.val_lt (((AdjoinRoot.modByMonicHom D.f_monic a).coeff j))
  have hq : D.p ≤ D.q := by
    change D.p ≤ D.p^D.r
    calc D.p = D.p^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right D.hp.pos D.hr
  have hs : D.q≤D.q^2 := by have := D.one_lt_q; nlinarith
  exact h.trans_le (hq.trans (hs.trans (Nat.le_pow_clog (by decide) _)))

theorem pack_inj {m w : ℕ} {v u : Fin m → ℕ} (hv : ∀ i, v i < 2^w) (hu : ∀ i, u i < 2^w)
    (h : packNat m w v = packNat m w u) : v=u := by
  funext i
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · have hh : i.val*w+j < m*w := calc
        _ < i.val*w+w := by omega
        _ = (i.val+1)*w := by ring
        _ ≤ _ := Nat.mul_le_mul_right w i.isLt
    have he := congrFun h ⟨_,hh⟩
    have hd : (i.val*w+j)/w=i.val := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,zero_add]
    have hm : (i.val*w+j)%w=j := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]
    simpa [packNat,hd,hm] using he
  · have hb := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤j)
    rw [Nat.testBit_lt_two_pow ((hv i).trans_le hb),Nat.testBit_lt_two_pow ((hu i).trans_le hb)]

theorem base_equal (D : FieldData) {a b : D.Fq} (ha : ∀ j<D.r, D.digit a j = D.digit b j) : a=b := by
  apply (AdjoinRoot.powerBasisAux' D.f_monic).repr.injective
  ext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  apply ZMod.val_injective
  exact ha i.val (D.f_deg ▸ i.isLt)

theorem field_code_inj (D : FieldData) : Function.Injective (fq2Code D) := by
  intro z z' hz
  let coeff := fun u : D.Fq2 => (AdjoinRoot.modByMonicHom D.F_monic u).coeff
  let words := fun (u : D.Fq2) (i : Fin (2*D.r)) =>
    if i.val < D.r then D.digit (coeff u 0) i.val else D.digit (coeff u 1) (i.val-D.r)
  have hword (u : D.Fq2) (i : Fin (2*D.r)) : words u i < 2^D.labW := by
    unfold words
    split <;> apply digit_bound
  have he := pack_inj (hword z) (hword z') hz
  have h0 : coeff z 0 = coeff z' 0 := by
    apply base_equal D
    intro j hj
    have h := congrFun he ⟨j,by omega⟩
    simpa [words,hj] using h
  have h1 : coeff z 1 = coeff z' 1 := by
    apply base_equal D
    intro j hj
    have h := congrFun he ⟨D.r+j,by omega⟩
    simpa [words] using h
  apply (AdjoinRoot.powerBasisAux' D.F_monic).repr.injective
  ext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  change coeff z i.val = coeff z' i.val
  have hi : i.val<2 := D.F_deg ▸ i.isLt
  rcases (show i.val=0 ∨ i.val=1 by omega) with h|h
  · rwa [h]
  · rwa [h]


end CharacterPhaseMathRL


set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputOperands GL2QFT.Circuits.BranchOutputProgram
open GL2QFT.Supplement.AGammaGates

namespace BranchOutputProgramMathRL

def coeff (D : FieldData) (z : D.Fq2) (j : ℕ) :=
  ((AdjoinRoot.modByMonicHom D.F_monic) z).coeff j

lemma ext_coeff (D : FieldData) {z w : D.Fq2}
    (h0 : coeff D z 0=coeff D w 0) (h1 : coeff D z 1=coeff D w 1) : z=w := by
  apply (AdjoinRoot.powerBasisAux' D.F_monic).repr.injective
  ext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  have hi : i.val < 2 := D.F_deg ▸ i.isLt
  rcases (show i.val=0 ∨ i.val=1 by omega) with he|he
  · exact he ▸ h0
  · exact he ▸ h1

lemma quadraticEval_mk (D : FieldData) (a b : D.Fq) :
    quadraticEval D a b = AdjoinRoot.mk D.F (Polynomial.C a+Polynomial.C b*Polynomial.X) := by
  simp [quadraticEval,map_add,map_mul]

lemma quadraticEval_coeff (D : FieldData) (a b : D.Fq) :
    coeff D (quadraticEval D a b) 0=a ∧ coeff D (quadraticEval D a b) 1=b := by
  have hp : (Polynomial.C a+Polynomial.C b*Polynomial.X).natDegree≤1 := by
    apply le_trans (Polynomial.natDegree_add_le _ _)
    apply max_le
    · simp
    · apply le_trans Polynomial.natDegree_mul_le
      simp
  have hdeg : (Polynomial.C a+Polynomial.C b*Polynomial.X).degree < D.F.degree := by
    apply Polynomial.degree_lt_degree
    rw [D.F_deg]
    omega
  simp only [coeff,quadraticEval_mk,AdjoinRoot.modByMonicHom_mk]
  rw [(Polynomial.modByMonic_eq_self_iff D.F_monic).mpr hdeg]
  simp

lemma quadraticEval_coeffs (D : FieldData) (z : D.Fq2) :
    quadraticEval D (coeff D z 0) (coeff D z 1)=z :=
  ext_coeff D (quadraticEval_coeff D _ _).1 (quadraticEval_coeff D _ _).2

lemma quadraticEval_eq_zero (D : FieldData) (a b : D.Fq) :
    quadraticEval D a b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    have h0 := (quadraticEval_coeff D a b).1
    have h1 := (quadraticEval_coeff D a b).2
    rw [h] at h0 h1
    simpa [coeff] using And.intro h0.symm h1.symm
  · rintro ⟨rfl,rfl⟩
    simp [quadraticEval]

lemma root_relation (D : FieldData) :
    AdjoinRoot.root D.F ^ 2 + algebraMap D.Fq D.Fq2 (D.F.coeff 1)*AdjoinRoot.root D.F +
      algebraMap D.Fq D.Fq2 (D.F.coeff 0)=0 := by
  have h2 : D.F.coeff 2=1 := D.F_deg ▸ D.F_monic.coeff_natDegree
  have hf := Polynomial.as_sum_range' D.F 3 (by rw [D.F_deg]; decide)
  have hf' : D.F=Polynomial.C (D.F.coeff 0)+Polynomial.C (D.F.coeff 1)*Polynomial.X+Polynomial.X^2 := by
    simpa [Finset.sum_range_succ,h2,←Polynomial.C_mul_X_pow_eq_monomial] using hf
  have hr := congrArg (AdjoinRoot.mk D.F) hf'
  simp only [AdjoinRoot.mk_self,map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at hr
  change 0 = algebraMap D.Fq D.Fq2 (D.F.coeff 0)+algebraMap D.Fq D.Fq2 (D.F.coeff 1)*AdjoinRoot.root D.F+
    AdjoinRoot.root D.F^2 at hr
  linear_combination -hr

lemma quadratic_product (D : FieldData) (c b : D.Fq) :
    quadraticEval D c b * quadraticEval D (c-D.F.coeff 1*b) (-b)=
      algebraMap D.Fq D.Fq2 (denominator D c b) := by
  simp only [quadraticEval,denominator,map_add,map_sub,map_mul,map_neg]
  linear_combination -(algebraMap D.Fq D.Fq2 b)^2 * root_relation D

lemma denominator_nonzero (D : FieldData) (c b : D.Fq) (h : quadraticEval D c b≠0) :
    denominator D c b≠0 := by
  intro hd
  have hp := quadratic_product D c b
  rw [hd,map_zero] at hp
  have hz : quadraticEval D (c-D.F.coeff 1*b) (-b)=0 :=
    mul_left_cancel₀ h (hp.trans (mul_zero _).symm)
  obtain ⟨hc,hb⟩ := (quadraticEval_eq_zero D _ _).mp hz
  have hb' : b=0 := neg_eq_zero.mp hb
  have hc' : c=0 := by simpa [hb'] using hc
  exact h ((quadraticEval_eq_zero D _ _).mpr ⟨hc',hb'⟩)

lemma quadratic_inverse (D : FieldData) (c b : D.Fq) :
    (quadraticEval D c b)⁻¹ = quadraticEval D
      ((c-D.F.coeff 1*b)*(denominator D c b)⁻¹) (-b*(denominator D c b)⁻¹) := by
  by_cases hz : quadraticEval D c b=0
  · obtain ⟨rfl,rfl⟩ := (quadraticEval_eq_zero D _ _).mp hz
    simp [quadraticEval,denominator]
  · have hd := denominator_nonzero D c b hz
    have hm : quadraticEval D c b * quadraticEval D
        ((c-D.F.coeff 1*b)*(denominator D c b)⁻¹) (-b*(denominator D c b)⁻¹) = 1 := by
      calc _ = (quadraticEval D c b * quadraticEval D (c-D.F.coeff 1*b) (-b)) *
          algebraMap D.Fq D.Fq2 ((denominator D c b)⁻¹) := by
            simp only [quadraticEval,map_add,map_sub,map_mul,map_neg]
            ring
        _ = 1 := by rw [quadratic_product,←map_mul,mul_inv_cancel₀ hd,map_one]
    exact inv_eq_of_mul_eq_one_right hm

lemma quadratic_ratio (D : FieldData) (z : D.Fq2) (hz : z≠-1) :
    let a := coeff D z 0
    let b := coeff D z 1
    let c := 1+a
    let d := (denominator D c b)⁻¹
    z/(1+z)=quadraticEval D (1-(c-D.F.coeff 1*b)*d) (b*d) := by
  dsimp only
  have he : 1+z=quadraticEval D (1+coeff D z 0) (coeff D z 1) := by
    conv_lhs => rw [←quadraticEval_coeffs D z]
    simp only [quadraticEval,map_add,map_one]
    ring
  have h0 : 1+z≠0 := by intro h; exact hz (by linear_combination h)
  have h := quadratic_inverse D (1+coeff D z 0) (coeff D z 1)
  rw [←he] at h
  calc z/(1+z)=1-(1+z)⁻¹ := by field_simp; ring
    _ = _ := by rw [h]; simp only [quadraticEval,map_sub,map_mul,map_one,map_neg]; ring

lemma fermat_inverse (D : FieldData) (hq : 2 < D.q) (x : D.Fq) : x^(D.q-2)=x⁻¹ := by
  by_cases hx : x=0
  · simp [hx,show D.q-2≠0 by omega]
  · let u : D.Fqˣ := Units.mk0 x hx
    have hu : u^(D.q-1)=1 := by
      rw [←CharacterPhaseMathRL.card_Fq_units D]
      exact pow_card_eq_one
    have hxpow : x^(D.q-1)=1 := by simpa [u] using congrArg Units.val hu
    apply (inv_eq_of_mul_eq_one_left _).symm
    calc x^(D.q-2)*x=x^(D.q-1) := by rw [←pow_succ]; congr 1; omega
      _ = 1 := hxpow

lemma coeff_one (D : FieldData) : coeff D 1 0=1 ∧ coeff D 1 1=0 := by
  simpa [quadraticEval] using quadraticEval_coeff D 1 0

lemma coeff_neg_one (D : FieldData) : coeff D (-1) 0=-1 ∧ coeff D (-1) 1=0 := by
  simpa [quadraticEval] using quadraticEval_coeff D (-1) 0

lemma exceptional_iff (D : FieldData) (z : D.Fq2) :
    z=1 ∨ z=-1 ↔ (coeff D z 0=1 ∧ coeff D z 1=0) ∨ (coeff D z 0=-1 ∧ coeff D z 1=0) := by
  constructor
  · rintro (rfl|rfl)
    · exact .inl (coeff_one D)
    · exact .inr (coeff_neg_one D)
  · rintro (⟨h0,h1⟩|⟨h0,h1⟩)
    · exact .inl (ext_coeff D (h0.trans (coeff_one D).1.symm) (h1.trans (coeff_one D).2.symm))
    · exact .inr (ext_coeff D (h0.trans (coeff_neg_one D).1.symm) (h1.trans (coeff_neg_one D).2.symm))

lemma split_nonzero (D : FieldData) (b : BranchSrc D) : splitScalar D b≠0 := by
  rcases b with ⟨⟨tag,r⟩,h⟩
  unfold splitScalar
  split
  · exact one_ne_zero
  next hr =>
    split
    · exact one_ne_zero
    next ht =>
      have htag : tag=false := Bool.eq_false_iff.mpr ht
      change (tag=false ∧ ∃ a : D.Fq,a≠0 ∧ r=algebraMap D.Fq D.Fq2 a) ∨
        (tag=true ∧ r≠0 ∧ r^(D.q+1)=1) at h
      rcases h with ⟨_,a,_,rfl⟩|⟨htag',_,_⟩
      · rw [branchRatio_coeff_base]
        apply inv_ne_zero
        intro he
        have ha : a=-1 := by linear_combination he
        exact hr (.inr (by simp [ha]))
      · simp_all

lemma nonsplit_nonzero (D : FieldData) (b : BranchSrc D) : nonsplitScalar D b≠0 := by
  rcases b with ⟨⟨tag,r⟩,h⟩
  unfold nonsplitScalar
  split
  · exact one_ne_zero
  next hr =>
    split
    next ht =>
      have htag : tag=true := ht
      change (tag=false ∧ ∃ a : D.Fq,a≠0 ∧ r=algebraMap D.Fq D.Fq2 a) ∨
        (tag=true ∧ r≠0 ∧ r^(D.q+1)=1) at h
      have h0 : r≠0 := by rcases h with h|h <;> simp_all
      apply div_ne_zero h0
      intro he
      exact hr (.inr (by linear_combination he))
    · exact one_ne_zero

lemma values_correct (D : FieldData) (hq : 2 < D.q) (x : D.Lab × BranchSrc D) :
    (values D (coordinates D x)).1=splitScalar D x.2 ∧
    quadraticEval D (values D (coordinates D x)).2.1 (values D (coordinates D x)).2.2=nonsplitScalar D x.2 := by
  rcases x with ⟨γ,⟨⟨tag,z⟩,h⟩⟩
  simp only [values,coordinates,splitScalar,nonsplitScalar]
  by_cases he : z=1 ∨ z=-1
  · have hc := (exceptional_iff D z).mp he
    simp only [coeff] at hc
    simp [hc,he,quadraticEval]
  · have hc := (exceptional_iff D z).not.mp he
    simp only [coeff] at hc
    cases tag
    · simp [hc,he,fermat_inverse D hq,quadraticEval]
    · constructor
      · simp [hc,he]
      · simpa [hc,he,coeff,fermat_inverse D hq] using (quadratic_ratio D z (fun e=>he (.inr e))).symm

lemma pairCode_eval (D : FieldData) (a b : D.Fq) :
    fieldPairCode D (a,b)=fq2Code D (quadraticEval D a b) := by
  unfold fieldPairCode fq2Code
  congr 1
  funext i
  change (if i.val < D.r then D.digit a i.val else D.digit b (i.val-D.r)) = _
  have h0 := (quadraticEval_coeff D a b).1
  have h1 := (quadraticEval_coeff D a b).2
  simp only [coeff] at h0 h1
  rw [h0,h1]

lemma unitOrOne_val {K : Type*} [Field K] (x : K) (hx : x≠0) : (unitOrOne x : K)=x := by
  simp [unitOrOne,hx]

lemma input_correct (D : FieldData) (x : D.Lab × BranchSrc D) :
    inputCode D (coordinates D x)=gammaFq2BranchCode D x := rfl

lemma output_correct (D : FieldData) (hq : 2 < D.q) (x : D.Lab × BranchSrc D) :
    outputCode D (coordinates D x)=BranchOutputOperands.code D x := by
  have hs := (values_correct D hq x).1
  have hn := (values_correct D hq x).2
  simp only [outputCode,BranchOutputOperands.code,framedCode,view,charCode,appendCode]
  rw [input_correct,unitOrOne_val _ (split_nonzero D x.2),
    unitOrOne_val _ (nonsplit_nonzero D x.2)]
  rw [hs,pairCode_eval,hn]
  rfl

lemma coordinates_inj (D : FieldData) : Function.Injective (coordinates D) := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun z : Input D=>z.1) h
  · apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : Input D=>z.2.1) h
    · apply ext_coeff D
      · exact congrArg (fun z : Input D=>z.2.2.1) h
      · exact congrArg (fun z : Input D=>z.2.2.2) h

end BranchOutputProgramMathRL
theorem solution (D : FieldData) (hq : 2 < D.q) (x : D.Lab × BranchSrc D) :
    inputCode D (coordinates D x)=gammaFq2BranchCode D x ∧
    outputCode D (coordinates D x)=BranchOutputOperands.code D x :=
  ⟨BranchOutputProgramMathRL.input_correct D x,BranchOutputProgramMathRL.output_correct D hq x⟩
