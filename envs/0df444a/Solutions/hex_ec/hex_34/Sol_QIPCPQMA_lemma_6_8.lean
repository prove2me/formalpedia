-- Prove2me | solution 1 for QIPCPQMA.lemma_6_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:31.508398+00:00
-- url     : https://prove2.me/submissions/49cffdce-cfb4-43e3-afb1-846599e84d68

import Definitions.hex_f5.hex_77.Def_QIPCPQMA_Setup

open QIPCPQMA Matrix

section Infra

variable {M : ℕ}

private lemma F2_add_self (e : F2Vec M) : e + e = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize e i = t
  fin_cases t <;> decide

private lemma zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  fin_cases t <;> decide

private lemma h10 : (1 : ZMod 2) ≠ 0 := by decide
private lemma h11 : (1 : ZMod 2) + 1 = 0 := by decide

private lemma sgn_zero' : sgn 0 = 1 := by simp [sgn]
private lemma sgn_one' : sgn 1 = -1 := by simp [sgn, h10]

private lemma sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  fin_cases x <;> fin_cases y
  · show sgn (0 + 0) = sgn 0 * sgn 0
    rw [add_zero, sgn_zero']; ring
  · show sgn (0 + 1) = sgn 0 * sgn 1
    rw [zero_add, sgn_zero']; ring
  · show sgn (1 + 0) = sgn 1 * sgn 0
    rw [add_zero, sgn_zero']; ring
  · show sgn (1 + 1) = sgn 1 * sgn 1
    rw [h11, sgn_zero', sgn_one']; ring

private lemma sgn_mul_self (x : ZMod 2) : sgn x * sgn x = 1 := by
  fin_cases x
  · show sgn 0 * sgn 0 = 1
    rw [sgn_zero']; ring
  · show sgn 1 * sgn 1 = 1
    rw [sgn_one']; ring

private lemma star_sgn (x : ZMod 2) : star (sgn x) = sgn x := by
  fin_cases x
  · show star (sgn 0) = sgn 0
    rw [sgn_zero']; simp
  · show star (sgn 1) = sgn 1
    rw [sgn_one']; simp

private lemma norm_sgn (x : ZMod 2) : ‖sgn x‖ = 1 := by
  fin_cases x
  · show ‖sgn 0‖ = 1
    rw [sgn_zero']; simp
  · show ‖sgn 1‖ = 1
    rw [sgn_one']; simp

private lemma pauliX_mulVec (e : F2Vec M) (v : QVec M) (y : F2Vec M) :
    (pauliX e *ᵥ v) y = v (y + e) := by
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + e)]
  · rw [add_assoc, F2_add_self, add_zero]; simp
  · intro x _ hx
    have : y ≠ x + e := by
      intro h; apply hx; rw [h, add_assoc, F2_add_self, add_zero]
    simp [this]
  · simp

private lemma pauliZ_mulVec (f : F2Vec M) (v : QVec M) (y : F2Vec M) :
    (pauliZ f *ᵥ v) y = sgn (f ⬝ᵥ y) * v y := by
  simp [pauliZ, mulVec_diagonal]

private lemma phi_apply (a b : F2Vec M) (η : QVec M) (y : F2Vec M) :
    ((pauliX a * pauliZ b) *ᵥ η) y = sgn (b ⬝ᵥ (y + a)) * η (y + a) := by
  rw [← mulVec_mulVec, pauliX_mulVec, pauliZ_mulVec]

private lemma qinner_smul_left (c : ℂ) (x y : QVec M) : qinner (c • x) y = star c * qinner x y := by
  simp only [qinner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_); ring

private lemma qinner_smul_right (c : ℂ) (x y : QVec M) : qinner x (c • y) = c * qinner x y := by
  simp only [qinner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_); ring

private lemma qinner_sum_left {ι : Type*} (S : Finset ι) (x : ι → QVec M) (y : QVec M) :
    qinner (∑ i ∈ S, x i) y = ∑ i ∈ S, qinner (x i) y := by
  simp only [qinner, Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

private lemma qinner_sum_right {ι : Type*} (S : Finset ι) (x : QVec M) (y : ι → QVec M) :
    qinner x (∑ i ∈ S, y i) = ∑ i ∈ S, qinner x (y i) := by
  simp only [qinner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma qinner_pauliX (e : F2Vec M) (x y : QVec M) :
    qinner (pauliX e *ᵥ x) y = qinner x (pauliX e *ᵥ y) := by
  simp only [qinner, pauliX_mulVec]
  exact Fintype.sum_equiv (Equiv.addRight e) _ _ (fun z => by
    simp [add_assoc, F2_add_self])

private lemma qinner_pauliZ (f : F2Vec M) (x y : QVec M) :
    qinner (pauliZ f *ᵥ x) y = qinner x (pauliZ f *ᵥ y) := by
  simp only [qinner, pauliZ_mulVec, star_mul', star_sgn]
  refine Finset.sum_congr rfl (fun z _ => ?_); ring

private lemma nsq_eq_re_qinner (v : QVec M) : nsq v = (qinner v v).re := by
  rw [nsq, qinner, Complex.re_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma nsq_pauliX (e : F2Vec M) (v : QVec M) : nsq (pauliX e *ᵥ v) = nsq v := by
  simp only [nsq, pauliX_mulVec]
  exact Fintype.sum_equiv (Equiv.addRight e) _ _ (fun z => rfl)

private lemma nsq_pauliZ (f : F2Vec M) (v : QVec M) : nsq (pauliZ f *ᵥ v) = nsq v := by
  simp only [nsq, pauliZ_mulVec, norm_mul, norm_sgn, one_mul]

private lemma nsq_orth_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (v : ι → QVec M)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → qinner (v i) (v j) = 0) :
    nsq (∑ i ∈ S, c i • v i) = ∑ i ∈ S, ‖c i‖ ^ 2 * nsq (v i) := by
  rw [nsq_eq_re_qinner, qinner_sum_left]
  have h : ∀ i ∈ S, qinner (c i • v i) (∑ j ∈ S, c j • v j) =
      ((‖c i‖ ^ 2 : ℝ) : ℂ) * qinner (v i) (v i) := by
    intro i hi
    rw [qinner_sum_right, Finset.sum_eq_single i]
    · rw [qinner_smul_left, qinner_smul_right, ← mul_assoc, Complex.star_def, Complex.conj_mul']
      push_cast; ring
    · intro j hj hji
      rw [qinner_smul_left, qinner_smul_right, horth i hi j hj (Ne.symm hji)]; ring
    · intro hi'; exact absurd hi hi'
  rw [Finset.sum_congr rfl h, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsq_eq_re_qinner, Complex.re_ofReal_mul]

end Infra

section Code

variable {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2)) (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2))

private lemma eig_X (a b : F2Vec M) (η : QVec M) (hη : InCode HX HZ η) (k : Fin cX) :
    pauliX (HX k) *ᵥ ((pauliX a * pauliZ b) *ᵥ η) =
      sgn ((HX *ᵥ b) k) • ((pauliX a * pauliZ b) *ᵥ η) := by
  funext y
  rw [pauliX_mulVec, phi_apply, Pi.smul_apply, phi_apply, smul_eq_mul]
  have h1 : η (y + HX k + a) = η (y + a) := by
    have := congrFun (hη.1 k) (y + a)
    rw [pauliX_mulVec] at this
    rw [show y + HX k + a = y + a + HX k by abel]; exact this
  rw [h1, show y + HX k + a = (y + a) + HX k by abel, dotProduct_add, sgn_add]
  have h2 : b ⬝ᵥ HX k = (HX *ᵥ b) k := by
    rw [dotProduct_comm]; rfl
  rw [h2]; ring

private lemma eig_Z (a b : F2Vec M) (η : QVec M) (hη : InCode HX HZ η) (k : Fin cZ) :
    pauliZ (HZ k) *ᵥ ((pauliX a * pauliZ b) *ᵥ η) =
      sgn ((HZ *ᵥ a) k) • ((pauliX a * pauliZ b) *ᵥ η) := by
  funext y
  rw [pauliZ_mulVec, Pi.smul_apply, smul_eq_mul, phi_apply]
  have h1 : η (y + a) = sgn (HZ k ⬝ᵥ (y + a)) * η (y + a) := by
    have := congrFun (hη.2 k) (y + a)
    rw [pauliZ_mulVec] at this
    exact this.symm
  conv_lhs => rw [h1]
  rw [dotProduct_add (HZ k) y a, sgn_add]
  have h2 : HZ k ⬝ᵥ a = (HZ *ᵥ a) k := rfl
  rw [h2]
  have := sgn_mul_self (HZ k ⬝ᵥ y)
  linear_combination (sgn ((HZ *ᵥ a) k) * sgn (b ⬝ᵥ (y + a)) * η (y + a)) * this

end Code

section Rank

private lemma zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · left; rfl
  · right; rfl

private lemma sgn_ne {t t' : ZMod 2} (h : t ≠ t') : sgn t ≠ sgn t' := by
  rcases zmod2_cases t with rfl | rfl <;> rcases zmod2_cases t' with rfl | rfl
  · exact absurd rfl h
  · rw [sgn_zero', sgn_one']; norm_num
  · rw [sgn_zero', sgn_one']; norm_num
  · exact absurd rfl h

private lemma val_le_one (t : ZMod 2) : t.val ≤ 1 := by
  rcases zmod2_cases t with rfl | rfl <;> decide

private lemma lexRankVec_succ {M : ℕ} (a : F2Vec (M + 1)) :
    lexRankVec a = (a 0).val * 2 ^ M + lexRankVec (fun i : Fin M => a i.succ) := by
  unfold lexRankVec
  rw [Fin.sum_univ_succ]
  congr 1
  all_goals first
    | (simp; done)
    | (refine Finset.sum_congr rfl (fun i _ => ?_)
       simp only [Fin.val_succ]
       congr 2
       omega)

private lemma lexRankVec_lt : ∀ {M : ℕ} (a : F2Vec M), lexRankVec a < 2 ^ M
  | 0, a => by simp [lexRankVec]
  | M + 1, a => by
    rw [lexRankVec_succ]
    have h1 := lexRankVec_lt (fun i : Fin M => a i.succ)
    have h2 := val_le_one (a 0)
    rw [pow_succ]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h | h <;> rw [h] <;> omega

private lemma lexRankVec_inj : ∀ {M : ℕ} (a a' : F2Vec M), lexRankVec a = lexRankVec a' → a = a'
  | 0, a, a' => fun _ => funext (fun i => Fin.elim0 i)
  | M + 1, a, a' => by
    intro h
    rw [lexRankVec_succ, lexRankVec_succ] at h
    have h1 := lexRankVec_lt (fun i : Fin M => a i.succ)
    have h1' := lexRankVec_lt (fun i : Fin M => a' i.succ)
    have hv := val_le_one (a 0)
    have hv' := val_le_one (a' 0)
    have hval : (a 0).val = (a' 0).val ∧
        lexRankVec (fun i : Fin M => a i.succ) = lexRankVec (fun i : Fin M => a' i.succ) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with h0 | h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv' with h0' | h0' <;>
      rw [h0, h0'] at h ⊢ <;> omega
    have htail := lexRankVec_inj _ _ hval.2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ZMod.val_injective _ hval.1
    · exact congrFun htail j

private lemma lexRank_inj {M : ℕ} (a b a' b' : F2Vec M) (h : lexRank a b = lexRank a' b') :
    a = a' ∧ b = b' := by
  unfold lexRank at h
  have hb := lexRankVec_lt b
  have hb' := lexRankVec_lt b'
  have hP : 0 < 2 ^ M := by positivity
  have e1 : (lexRankVec a * 2 ^ M + lexRankVec b) / 2 ^ M = lexRankVec a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hb, zero_add]
  have e2 : (lexRankVec a' * 2 ^ M + lexRankVec b') / 2 ^ M = lexRankVec a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hb', zero_add]
  have ha : lexRankVec a = lexRankVec a' := by rw [← e1, ← e2, h]
  refine ⟨lexRankVec_inj _ _ ha, lexRankVec_inj _ _ ?_⟩
  rw [ha] at h
  omega

private lemma repSet_unique {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (ab ab' : F2Vec M × F2Vec M)
    (hab : ab ∈ repSet HX HZ) (hab' : ab' ∈ repSet HX HZ)
    (h1 : HZ *ᵥ ab.1 = HZ *ᵥ ab'.1) (h2 : HX *ᵥ ab.2 = HX *ᵥ ab'.2) : ab = ab' := by
  unfold repSet at hab hab'
  rw [Finset.mem_filter] at hab hab'
  have c1 := hab.2 ab'.1 ab'.2 h1.symm h2.symm
  have c2 := hab'.2 ab.1 ab.2 h1 h2
  have hlex : lexRank ab.1 ab.2 = lexRank ab'.1 ab'.2 := by omega
  obtain ⟨e1, e2⟩ := lexRank_inj _ _ _ _ hlex
  exact Prod.ext e1 e2

end Rank


section Dual

private lemma dot_single {n : ℕ} (c : F2Vec n) (k : Fin n) : c ⬝ᵥ Pi.single k 1 = c k := by
  simp [dotProduct, Pi.single_apply]

private lemma dot_single_left {n : ℕ} (c : F2Vec n) (k : Fin n) : Pi.single k 1 ⬝ᵥ c = c k := by
  rw [dotProduct_comm, dot_single]

/-- Duality over `𝔽₂`: a vector outside the column space of `H` is detected by a vector of the
left kernel. -/
private lemma exists_dual_vec {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (s : F2Vec m)
    (hs : ∀ b, H *ᵥ b ≠ s) : ∃ c : F2Vec m, Hᵀ *ᵥ c = 0 ∧ c ⬝ᵥ s = 1 := by
  have hnot : s ∉ LinearMap.range (Matrix.mulVecLin H) := by
    rintro ⟨b, hb⟩; exact hs b hb
  obtain ⟨f, hfs, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  set c : F2Vec m := fun k => f (Pi.single k 1) with hc
  have hfc : ∀ x : F2Vec m, f x = c ⬝ᵥ x := by
    intro x
    have hx : x = ∑ k, x k • (Pi.single k 1 : F2Vec m) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, hc]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  refine ⟨c, ?_, ?_⟩
  · funext j
    have hmem : f (H *ᵥ Pi.single j 1) = 0 := by
      have : H *ᵥ Pi.single j 1 ∈ LinearMap.range (Matrix.mulVecLin H) := ⟨_, rfl⟩
      have h2 : f (H *ᵥ Pi.single j 1) ∈ (LinearMap.range (Matrix.mulVecLin H)).map f :=
        Submodule.mem_map_of_mem this
      rw [hf] at h2
      exact (Submodule.mem_bot _).mp h2
    rw [hfc, dotProduct_mulVec] at hmem
    simp only [Pi.zero_apply]
    rw [← hmem, dot_single]
    simp [vecMul, mulVec, dotProduct, transpose_apply, mul_comm]
  · rw [← hfc]
    rcases zmod2_cases (f s) with h | h
    · exact absurd h hfs
    · exact h

end Dual

section Proj

variable {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2)) (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2))

/-- The syndrome component of `v` for the syndrome pair `(sX, sZ)`. -/
private noncomputable def Qs (sX : F2Vec cX) (sZ : F2Vec cZ) (v : QVec M) : QVec M :=
  fun y => if HZ *ᵥ y = sZ then
    (1 / 2 ^ cX : ℂ) * ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c) else 0

private lemma char_sum {n : ℕ} (c : F2Vec n) :
    ∑ s : F2Vec n, sgn (c ⬝ᵥ s) = if c = 0 then (2 : ℂ) ^ n else 0 := by
  split_ifs with hc
  · subst hc
    simp only [zero_dotProduct, sgn_zero', Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
      by_contra h; push_neg at h; exact hc (funext h)
    have hk1 : c k = 1 := (zmod2_cases (c k)).resolve_left hk
    have key : ∑ s : F2Vec n, sgn (c ⬝ᵥ s) = ∑ s : F2Vec n, -sgn (c ⬝ᵥ s) := by
      refine Fintype.sum_equiv (Equiv.addRight (Pi.single k 1)) _ _ (fun s => ?_)
      simp only [Equiv.coe_addRight]
      rw [dotProduct_add, dot_single, hk1, sgn_add, sgn_one']; ring
    rw [Finset.sum_neg_distrib] at key
    have : (2 : ℂ) * ∑ s : F2Vec n, sgn (c ⬝ᵥ s) = 0 := by linear_combination key
    simpa using this

private lemma sum_ite_syn {n : ℕ} (z : F2Vec n) (X : ℂ) :
    (∑ s : F2Vec n, if z = s then X else 0) = X := by
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_Qs (v : QVec M) (y : F2Vec M) :
    ∑ sX : F2Vec cX, ∑ sZ : F2Vec cZ, Qs HX HZ sX sZ v y = v y := by
  simp only [Qs]
  simp_rw [sum_ite_syn]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  simp_rw [char_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [if_true, mulVec_zero, add_zero]
    field_simp
  · intro c _ hc; simp [hc]
  · simp

private lemma css_HZ_HXt (hcss : IsCSS HX HZ) (c : F2Vec cX) : HZ *ᵥ (HXᵀ *ᵥ c) = 0 := by
  have h : HZ * HXᵀ = 0 := by
    have := congrArg Matrix.transpose hcss
    rw [transpose_mul, transpose_transpose, transpose_zero] at this
    exact this
  rw [mulVec_mulVec, h, zero_mulVec]

private lemma HXt_single (k : Fin cX) : HXᵀ *ᵥ (Pi.single k 1 : F2Vec cX) = HX k := by
  rw [mulVec_single_one]
  funext i
  rfl

private lemma css_HZ_HX (hcss : IsCSS HX HZ) (k : Fin cX) : HZ *ᵥ HX k = 0 := by
  rw [← HXt_single HX k, css_HZ_HXt HX HZ hcss]

private lemma Qs_zero_Z (sX : F2Vec cX) (sZ : F2Vec cZ) (h : ∀ a, HZ *ᵥ a ≠ sZ) (v : QVec M) :
    Qs HX HZ sX sZ v = 0 := by
  funext y
  simp [Qs, h y]

private lemma Qs_zero_X (sX : F2Vec cX) (sZ : F2Vec cZ) (h : ∀ b, HX *ᵥ b ≠ sX) (v : QVec M) :
    Qs HX HZ sX sZ v = 0 := by
  obtain ⟨c0, hc0, hc0s⟩ := exists_dual_vec HX sX h
  funext y
  simp only [Qs, Pi.zero_apply]
  split_ifs
  · have key : ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c) =
        ∑ c : F2Vec cX, -(sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c)) := by
      refine Fintype.sum_equiv (Equiv.addRight c0) _ _ (fun c => ?_)
      simp only [Equiv.coe_addRight]
      rw [add_dotProduct, hc0s, sgn_add, sgn_one', mulVec_add, hc0, add_zero]; ring
    rw [Finset.sum_neg_distrib] at key
    have : (2 : ℂ) * ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c) = 0 := by
      linear_combination key
    have h2 : ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c) = 0 := by simpa using this
    rw [h2, mul_zero]
  · rfl

private lemma Qs_shift (hcss : IsCSS HX HZ) (sX : F2Vec cX) (sZ : F2Vec cZ) (v : QVec M)
    (z : F2Vec M) (k : Fin cX) :
    Qs HX HZ sX sZ v (z + HX k) = sgn (sX k) * Qs HX HZ sX sZ v z := by
  simp only [Qs]
  rw [mulVec_add, css_HZ_HX HX HZ hcss k, add_zero]
  split_ifs
  · have key : ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (z + HX k + HXᵀ *ᵥ c) =
        ∑ c : F2Vec cX, sgn (sX k) * (sgn (c ⬝ᵥ sX) * v (z + HXᵀ *ᵥ c)) := by
      refine Fintype.sum_equiv (Equiv.addRight (Pi.single k 1)) _ _ (fun c => ?_)
      simp only [Equiv.coe_addRight]
      rw [add_dotProduct, dot_single_left, sgn_add, mulVec_add, HXt_single,
        show z + (HXᵀ *ᵥ c + HX k) = z + HX k + HXᵀ *ᵥ c by abel]
      have := sgn_mul_self (sX k)
      linear_combination (-(sgn (c ⬝ᵥ sX) * v (z + HX k + HXᵀ *ᵥ c))) * this
    rw [key, ← Finset.mul_sum]; ring
  · simp

end Proj

section PartA

variable {M : ℕ}

private lemma halfPlus_Z_apply (f : F2Vec M) (c : ZMod 2) (v : QVec M) (y : F2Vec M) :
    (halfPlus (sgn c • pauliZ f) *ᵥ v) y = (if f ⬝ᵥ y = c then v y else 0) := by
  rw [halfPlus, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pauliZ_mulVec]
  rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases (f ⬝ᵥ y) with h | h <;>
    simp [h, sgn_zero', sgn_one', h10] <;> ring

private lemma halfPlus_Z1_apply (f : F2Vec M) (v : QVec M) (y : F2Vec M) :
    (halfPlus (pauliZ f) *ᵥ v) y = (if f ⬝ᵥ y = 0 then v y else 0) := by
  have := halfPlus_Z_apply f 0 v y
  rw [sgn_zero', one_smul] at this
  exact this

private lemma prod_halfPlus_Z {m : ℕ} (l : List (Fin m)) (g : Matrix (Fin m) (Fin M) (ZMod 2))
    (c : Fin m → ZMod 2) (v : QVec M) (y : F2Vec M) :
    ((l.map fun j => halfPlus (sgn (c j) • pauliZ (g j))).prod *ᵥ v) y =
      (if ∀ j ∈ l, g j ⬝ᵥ y = c j then v y else 0) := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, halfPlus_Z_apply, ih]
    by_cases h1 : g i ⬝ᵥ y = c i
    · simp only [h1, if_true, List.mem_cons, forall_eq_or_imp, true_and]
    · simp [h1]

private lemma prod_halfPlus_Z1 {m : ℕ} (l : List (Fin m)) (g : Matrix (Fin m) (Fin M) (ZMod 2))
    (v : QVec M) (y : F2Vec M) :
    ((l.map fun j => halfPlus (pauliZ (g j))).prod *ᵥ v) y =
      (if ∀ j ∈ l, g j ⬝ᵥ y = 0 then v y else 0) := by
  have := prod_halfPlus_Z l g (fun _ => 0) v y
  simp only [sgn_zero', one_smul] at this
  exact this

private lemma halfPlus_X_fix (e : F2Vec M) (v : QVec M) (hv : ∀ y, v (y + e) = v y) :
    halfPlus (pauliX e) *ᵥ v = v := by
  funext y
  rw [halfPlus, smul_mulVec, add_mulVec, one_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pauliX_mulVec, hv]
  ring

private lemma prod_halfPlus_X_fix {m : ℕ} (l : List (Fin m)) (g : Matrix (Fin m) (Fin M) (ZMod 2))
    (v : QVec M)
    (hv : ∀ j, ∀ y, v (y + g j) = v y) :
    (l.map fun j => halfPlus (pauliX (g j))).prod *ᵥ v = v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, halfPlus_X_fix _ _ (hv i)]

end PartA

section PhiVec

variable {cX cZ M B : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2)) (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2))
  (G : Matrix (Fin B) (Fin M) (ZMod 2))

private lemma mulVec_eq_zero_iff {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (y : F2Vec n) :
    (∀ j ∈ List.finRange m, H j ⬝ᵥ y = 0) ↔ H *ᵥ y = 0 := by
  constructor
  · intro h; funext j; exact h j (List.mem_finRange j)
  · intro h j _; exact congrFun h j

private lemma mulVec_eq_iff {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (y : F2Vec n)
    (x : F2Vec m) :
    (∀ j ∈ List.finRange m, H j ⬝ᵥ y = x j) ↔ H *ᵥ y = x := by
  constructor
  · intro h; funext j; exact h j (List.mem_finRange j)
  · intro h j _; exact congrFun h j

private lemma phiVec_apply (hcss : IsCSS HX HZ) (x : F2Vec B) (y : F2Vec M) :
    phiVec HX HZ G x y =
      (if HZ *ᵥ y = 0 ∧ G *ᵥ y = x then ((Real.sqrt (2 ^ M) : ℝ) : ℂ)⁻¹ else 0) := by
  unfold phiVec
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set w : QVec M := ((List.finRange cZ).map fun j => halfPlus (pauliZ (HZ j))).prod *ᵥ plusState M
    with hw
  have hw' : ∀ z, w z = if HZ *ᵥ z = 0 then ((Real.sqrt (2 ^ M) : ℝ) : ℂ)⁻¹ else 0 := by
    intro z
    rw [hw, prod_halfPlus_Z1]
    by_cases h : HZ *ᵥ z = 0
    · rw [if_pos ((mulVec_eq_zero_iff HZ z).mpr h), if_pos h]; rfl
    · rw [if_neg (fun h' => h ((mulVec_eq_zero_iff HZ z).mp h')), if_neg h]
  have hfix : ∀ j, ∀ z, w (z + HX j) = w z := by
    intro j z
    rw [hw', hw', mulVec_add, css_HZ_HX HX HZ hcss j, add_zero]
  rw [prod_halfPlus_X_fix _ _ w hfix, prod_halfPlus_Z]
  by_cases h1 : G *ᵥ y = x
  · rw [if_pos ((mulVec_eq_iff G y x).mpr h1), hw']
    by_cases h2 : HZ *ᵥ y = 0 <;> simp [h1, h2]
  · rw [if_neg (fun h' => h1 ((mulVec_eq_iff G y x).mp h'))]
    simp [h1]

end PhiVec

section Dim

variable (C : CodeSetup)

private lemma pauli_comm_entry {M : ℕ} (e f : F2Vec M) (c : ℂ)
    (h : pauliX e * pauliZ f = c • (pauliZ f * pauliX e)) : c * sgn (f ⬝ᵥ e) = 1 := by
  have := congrFun (congrFun h e) 0
  simp only [pauliX, pauliZ, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, zero_add, if_true, dotProduct_zero, sgn_zero', mul_one,
    one_mul] at this
  rw [this]

private lemma hGF (i j : Fin C.B) : C.G j ⬝ᵥ C.F i = if i = j then 1 else 0 := by
  have h := pauli_comm_entry (C.F i) (C.G j) _ (C.logical.2.2.2.2.2.2.1 i j)
  split_ifs with hij
  · rw [if_pos hij] at h
    rcases zmod2_cases (C.G j ⬝ᵥ C.F i) with h0 | h0
    · rw [h0, sgn_zero'] at h; norm_num at h
    · exact h0
  · rw [if_neg hij, one_mul] at h
    rcases zmod2_cases (C.G j ⬝ᵥ C.F i) with h0 | h0
    · exact h0
    · rw [h0, sgn_one'] at h; norm_num at h

private lemma GFt (x : F2Vec C.B) : C.G *ᵥ (C.Fᵀ *ᵥ x) = x := by
  funext j
  show C.G j ⬝ᵥ (C.Fᵀ *ᵥ x) = x j
  rw [dotProduct_mulVec]
  have : C.G j ᵥ* C.Fᵀ = fun i => if i = j then 1 else 0 := by
    funext i
    rw [← hGF C i j]
    simp [vecMul, dotProduct, transpose_apply]
  rw [this]
  simp [dotProduct]

private lemma FGt (x : F2Vec C.B) : C.F *ᵥ (C.Gᵀ *ᵥ x) = x := by
  funext i
  show C.F i ⬝ᵥ (C.Gᵀ *ᵥ x) = x i
  rw [dotProduct_mulVec]
  have : C.F i ᵥ* C.Gᵀ = fun j => if i = j then 1 else 0 := by
    funext j
    rw [← hGF C i j, dotProduct_comm]
    simp [vecMul, dotProduct, transpose_apply]
  rw [this]
  simp [dotProduct]

private lemma G_HXt (c : F2Vec C.cX) : C.G *ᵥ (C.HXᵀ *ᵥ c) = 0 := by
  rw [mulVec_mulVec, C.logical.2.2.2.2.2.2.2.2, zero_mulVec]

private lemma F_HZt (c : F2Vec C.cZ) : C.F *ᵥ (C.HZᵀ *ᵥ c) = 0 := by
  rw [mulVec_mulVec, C.logical.2.2.2.2.2.2.2.1, zero_mulVec]

private lemma HX_HZt (c : F2Vec C.cZ) : C.HX *ᵥ (C.HZᵀ *ᵥ c) = 0 := by
  rw [mulVec_mulVec, C.css, zero_mulVec]

private lemma HZ_Ft (x : F2Vec C.B) : C.HZ *ᵥ (C.Fᵀ *ᵥ x) = 0 := by
  have h : C.HZ * C.Fᵀ = 0 := by
    have := congrArg Matrix.transpose C.logical.2.2.2.2.2.2.2.1
    rw [transpose_mul, transpose_transpose, transpose_zero] at this
    exact this
  rw [mulVec_mulVec, h, zero_mulVec]

private lemma HX_Gt (x : F2Vec C.B) : C.HX *ᵥ (C.Gᵀ *ᵥ x) = 0 := by
  have h : C.HX * C.Gᵀ = 0 := by
    have := congrArg Matrix.transpose C.logical.2.2.2.2.2.2.2.2
    rw [transpose_mul, transpose_transpose, transpose_zero] at this
    exact this
  rw [mulVec_mulVec, h, zero_mulVec]

open Module in
private lemma dim_facts :
    C.HX.rank + C.HZ.rank + C.B = C.M ∧ C.HX.rank ≤ C.M ∧ C.HZ.rank ≤ C.M := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin C.HX)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin C.HZ)
  rw [Module.finrank_fin_fun] at h1 h2
  have hB := C.hB
  unfold logicalDim at hB
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply'] at hB
  have hle : LinearMap.range (Matrix.mulVecLin C.HZᵀ) ≤ LinearMap.ker (Matrix.mulVecLin C.HX) := by
    rintro _ ⟨c, rfl⟩
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact HX_HZt C c
  have hle' := Submodule.finrank_mono hle
  have hrT : finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin C.HZᵀ)) = C.HZ.rank := by
    rw [← Matrix.rank_transpose C.HZ]; rfl
  have hrX : finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin C.HX)) = C.HX.rank := rfl
  have hrZ : finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin C.HZ)) = C.HZ.rank := rfl
  rw [hrT] at hB hle'
  omega

end Dim

section Decomp

variable (C : CodeSetup)

open Module in
/-- Generic decomposition: if `R + Im(Lᵀ)` injects into `ker H` with the right dimension. -/
private lemma decomp_gen {m c B M : ℕ} (H : Matrix (Fin m) (Fin M) (ZMod 2))
    (Hr : Matrix (Fin c) (Fin M) (ZMod 2)) (L : Matrix (Fin B) (Fin M) (ZMod 2))
    (K : Matrix (Fin B) (Fin M) (ZMod 2))
    (h1 : ∀ c', H *ᵥ (Hrᵀ *ᵥ c') = 0) (h2 : ∀ x, H *ᵥ (Lᵀ *ᵥ x) = 0)
    (h3 : ∀ c', K *ᵥ (Hrᵀ *ᵥ c') = 0) (h4 : ∀ x, K *ᵥ (Lᵀ *ᵥ x) = x)
    (hdim : Hr.rank + B + H.rank = M) :
    ∀ z, H *ᵥ z = 0 → ∃ c' x, z = Hrᵀ *ᵥ c' + Lᵀ *ᵥ x := by
  set R : Submodule (ZMod 2) (F2Vec M) := LinearMap.range (Matrix.mulVecLin Hrᵀ) with hR
  set ψ : (R × (Fin B → ZMod 2)) →ₗ[ZMod 2] F2Vec M := R.subtype.coprod (Matrix.mulVecLin Lᵀ)
    with hψ
  have hψapp : ∀ (r : R) (x : Fin B → ZMod 2), ψ (r, x) = (r : F2Vec M) + Lᵀ *ᵥ x := by
    intro r x
    simp only [hψ, LinearMap.coprod_apply, Submodule.subtype_apply, Matrix.mulVecLin_apply]
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨r, c', rfl⟩, x⟩ h
    rw [hψapp] at h
    simp only [Matrix.mulVecLin_apply] at h
    have hx : x = 0 := by
      have := congrArg (K *ᵥ ·) h
      simp only [mulVec_add, h3, h4, zero_add, mulVec_zero] at this
      exact this
    subst hx
    rw [mulVec_zero, add_zero] at h
    exact Prod.ext (Subtype.ext h) rfl
  have hle : LinearMap.range ψ ≤ LinearMap.ker (Matrix.mulVecLin H) := by
    rintro _ ⟨⟨⟨r, c', rfl⟩, x⟩, rfl⟩
    rw [hψapp]
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_add, h1, h2, add_zero]
  have hfin : finrank (ZMod 2) (LinearMap.range ψ) =
      finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin H)) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_fin_fun]
    have hk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin H)
    rw [Module.finrank_fin_fun] at hk
    have hrR : finrank (ZMod 2) R = Hr.rank := by
      rw [← Matrix.rank_transpose Hr]; rfl
    have hrH : finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin H)) = H.rank := rfl
    rw [hrR]
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
  intro z hz
  have hzk : z ∈ LinearMap.ker (Matrix.mulVecLin H) := by
    simpa [LinearMap.mem_ker] using hz
  rw [← heq] at hzk
  obtain ⟨⟨⟨r, c', rfl⟩, x⟩, hrx⟩ := hzk
  refine ⟨c', x, ?_⟩
  rw [← hrx, hψapp]
  rfl

private lemma decomp_Z (z : F2Vec C.M) (hz : C.HZ *ᵥ z = 0) :
    ∃ c x, z = C.HXᵀ *ᵥ c + C.Fᵀ *ᵥ x := by
  obtain ⟨hd, -, -⟩ := dim_facts C
  exact decomp_gen C.HZ C.HX C.F C.G (css_HZ_HXt C.HX C.HZ C.css) (HZ_Ft C) (G_HXt C) (GFt C)
    (by omega) z hz

private lemma decomp_X (w : F2Vec C.M) (hw : C.HX *ᵥ w = 0) :
    ∃ c x, w = C.HZᵀ *ᵥ c + C.Gᵀ *ᵥ x := by
  obtain ⟨hd, -, -⟩ := dim_facts C
  exact decomp_gen C.HX C.HZ C.G C.F (HX_HZt C) (HX_Gt C) (F_HZt C) (FGt C) (by omega) w hw

end Decomp

section CodeBasis

variable (C : CodeSetup)

/-- The support of the logical basis vector `x`. -/
private noncomputable def Tset (x : F2Vec C.B) : Finset (F2Vec C.M) :=
  Finset.univ.filter (fun y => C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x)

private lemma Tset_nonempty (x : F2Vec C.B) : (Tset C x).Nonempty :=
  ⟨C.Fᵀ *ᵥ x, by simp [Tset, HZ_Ft C, GFt C]⟩

private lemma nsq_phiVec (x : F2Vec C.B) :
    nsq (phiVec C.HX C.HZ C.G x) = (Tset C x).card / 2 ^ C.M := by
  unfold nsq
  simp_rw [phiVec_apply C.HX C.HZ C.G C.css]
  have h : ∀ y : F2Vec C.M, ‖(if C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x then
      (((Real.sqrt (2 ^ C.M) : ℝ) : ℂ))⁻¹ else 0)‖ ^ 2 =
      if C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x then 1 / 2 ^ C.M else 0 := by
    intro y
    split_ifs
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by positivity)]
      ring
    · simp
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [Tset]
  ring

private lemma codeBasis_apply (x : F2Vec C.B) (y : F2Vec C.M) :
    codeBasis C.HX C.HZ C.G x y =
      (if C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x then
        ((Real.sqrt ((Tset C x).card : ℝ))⁻¹ : ℝ) else 0) := by
  unfold codeBasis
  rw [nsq_phiVec, Pi.smul_apply, phiVec_apply C.HX C.HZ C.G C.css, smul_eq_mul]
  have hT : (0 : ℝ) < (Tset C x).card := by exact_mod_cast (Tset_nonempty C x).card_pos
  split_ifs
  · rw [Real.sqrt_div' _ (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    push_cast
    field_simp
  · simp

end CodeBasis

section Complete

variable (C : CodeSetup)

private lemma mulVec_eq_sum_rows {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (c : F2Vec m) :
    Hᵀ *ᵥ c = ∑ k, c k • H k := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_apply, transpose_apply, mul_comm]

private lemma code_shift_R {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (η : QVec M) (hη : InCode HX HZ η)
    (z : F2Vec M) (c : F2Vec cX) : η (z + HXᵀ *ᵥ c) = η z := by
  have key : ∀ v ∈ ({v | ∀ z, η (z + v) = η z} : Set (F2Vec M)),
      ∀ w ∈ ({v | ∀ z, η (z + v) = η z} : Set (F2Vec M)),
      v + w ∈ ({v | ∀ z, η (z + v) = η z} : Set (F2Vec M)) := by
    intro v hv w hw z
    rw [← add_assoc, hw, hv]
  have hmem : HXᵀ *ᵥ c ∈ ({v | ∀ z, η (z + v) = η z} : Set (F2Vec M)) := by
    rw [mulVec_eq_sum_rows]
    refine Finset.sum_induction _ (fun v => v ∈ ({v | ∀ z, η (z + v) = η z} : Set (F2Vec M)))
      (fun v w hv hw => key v hv w hw) (fun z => by simp) (fun k _ => ?_)
    intro z
    rcases zmod2_cases (c k) with h | h
    · rw [h, zero_smul, add_zero]
    · rw [h, one_smul]
      have := congrFun (hη.1 k) z
      rwa [pauliX_mulVec] at this
  exact hmem z

private lemma code_support {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (η : QVec M) (hη : InCode HX HZ η)
    (y : F2Vec M) (hy : η y ≠ 0) : HZ *ᵥ y = 0 := by
  funext k
  have := congrFun (hη.2 k) y
  rw [pauliZ_mulVec] at this
  have h2 : sgn (HZ k ⬝ᵥ y) = 1 := by
    have := mul_right_cancel₀ hy (this.trans (one_mul (η y)).symm)
    exact this
  rcases zmod2_cases (HZ k ⬝ᵥ y) with h | h
  · exact h
  · rw [h, sgn_one'] at h2; norm_num at h2

private lemma completeness (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    η = ∑ x : F2Vec C.B, qinner (codeBasis C.HX C.HZ C.G x) η • codeBasis C.HX C.HZ C.G x := by
  funext y
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hy : C.HZ *ᵥ y = 0
  · set x0 := C.G *ᵥ y with hx0
    rw [Finset.sum_eq_single x0]
    · have hT : (0 : ℝ) < (Tset C x0).card := by exact_mod_cast (Tset_nonempty C x0).card_pos
      have hconst : ∀ z ∈ Tset C x0, η z = η y := by
        intro z hz
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨c, x', hcx⟩ := decomp_Z C (z + y) (by rw [mulVec_add, hz.1, hy, add_zero])
        have hx' : x' = 0 := by
          have := congrArg (C.G *ᵥ ·) hcx
          simp only [mulVec_add, G_HXt, GFt, zero_add] at this
          rw [← this, hz.2, ← hx0, F2_add_self]
        rw [hx', mulVec_zero, add_zero] at hcx
        have hz' : z = y + C.HXᵀ *ᵥ c := by
          rw [← hcx, add_comm z y, ← add_assoc, F2_add_self, zero_add]
        rw [hz', code_shift_R C.HX C.HZ η hη]
      have hq : qinner (codeBasis C.HX C.HZ C.G x0) η =
          (((Tset C x0).card : ℝ) * ((Real.sqrt ((Tset C x0).card : ℝ))⁻¹ : ℝ) : ℂ) * η y := by
        unfold qinner
        have h1 : ∀ z, star (codeBasis C.HX C.HZ C.G x0 z) * η z =
            if z ∈ Tset C x0 then (((Real.sqrt ((Tset C x0).card : ℝ))⁻¹ : ℝ) : ℂ) * η y
            else 0 := by
          intro z
          rw [codeBasis_apply]
          by_cases hz : C.HZ *ᵥ z = 0 ∧ C.G *ᵥ z = x0
          · have hzT : z ∈ Tset C x0 := by simp [Tset, hz]
            rw [if_pos hz, if_pos hzT, Complex.star_def, Complex.conj_ofReal, hconst z hzT]
          · have hzT : z ∉ Tset C x0 := by simp [Tset, hz]
            rw [if_neg hz, if_neg hzT, Complex.ofReal_zero, star_zero, zero_mul]
        rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
      rw [hq, codeBasis_apply, if_pos ⟨hy, rfl⟩]
      have hs : Real.sqrt ((Tset C x0).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      have hs2 : Real.sqrt ((Tset C x0).card : ℝ) ^ 2 = (Tset C x0).card := Real.sq_sqrt hT.le
      have key : ((Tset C x0).card : ℝ) * (Real.sqrt ((Tset C x0).card : ℝ))⁻¹ *
          (Real.sqrt ((Tset C x0).card : ℝ))⁻¹ = 1 := by
        rw [mul_assoc, ← mul_inv, ← sq, hs2]; field_simp
      symm
      calc (((Tset C x0).card : ℝ) * ((Real.sqrt ((Tset C x0).card : ℝ))⁻¹ : ℝ) : ℂ) * η y *
            (((Real.sqrt ((Tset C x0).card : ℝ))⁻¹ : ℝ) : ℂ)
          = ((((Tset C x0).card : ℝ) * (Real.sqrt ((Tset C x0).card : ℝ))⁻¹ *
              (Real.sqrt ((Tset C x0).card : ℝ))⁻¹ : ℝ) : ℂ) * η y := by push_cast; ring
        _ = η y := by rw [key]; simp
    · intro x _ hx
      rw [codeBasis_apply, if_neg (fun h => hx (by rw [← h.2])), Complex.ofReal_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hη0 : η y = 0 := by
      by_contra h; exact hy (code_support C.HX C.HZ η hη y h)
    rw [hη0]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [codeBasis_apply, if_neg (fun h => hy h.1), Complex.ofReal_zero, mul_zero]

end Complete

section Decoding

variable {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2)) (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2))

private lemma XX_apply (a : F2Vec M) (v : QVec M) : pauliX a *ᵥ (pauliX a *ᵥ v) = v := by
  funext y; rw [pauliX_mulVec, pauliX_mulVec, add_assoc, F2_add_self, add_zero]

private lemma ZZ_apply (b : F2Vec M) (v : QVec M) : pauliZ b *ᵥ (pauliZ b *ᵥ v) = v := by
  funext y; rw [pauliZ_mulVec, pauliZ_mulVec, ← mul_assoc, sgn_mul_self, one_mul]

private lemma qinner_XZ_XZ (a b : F2Vec M) (u w : QVec M) :
    qinner ((pauliX a * pauliZ b) *ᵥ u) ((pauliX a * pauliZ b) *ᵥ w) = qinner u w := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, qinner_pauliX, XX_apply, qinner_pauliZ, ZZ_apply]

private lemma orth_syn (ab ab' : F2Vec M × F2Vec M) (u w : QVec M) (hu : InCode HX HZ u)
    (hw : InCode HX HZ w) (h : ¬ (HZ *ᵥ ab.1 = HZ *ᵥ ab'.1 ∧ HX *ᵥ ab.2 = HX *ᵥ ab'.2)) :
    qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ u) ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ w) = 0 := by
  by_cases hX2 : HX *ᵥ ab.2 = HX *ᵥ ab'.2
  · have hZ1 : HZ *ᵥ ab.1 ≠ HZ *ᵥ ab'.1 := fun h' => h ⟨h', hX2⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hZ1
    have e1 := eig_Z HX HZ ab.1 ab.2 u hu k
    have e2 := eig_Z HX HZ ab'.1 ab'.2 w hw k
    have key := qinner_pauliZ (HZ k) ((pauliX ab.1 * pauliZ ab.2) *ᵥ u)
      ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ w)
    rw [e1, e2, qinner_smul_left, qinner_smul_right, star_sgn] at key
    have hs := sgn_ne hk
    have : (sgn ((HZ *ᵥ ab.1) k) - sgn ((HZ *ᵥ ab'.1) k)) *
        qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ u) ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ w) = 0 := by
      rw [sub_mul, key, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hX2
    have e1 := eig_X HX HZ ab.1 ab.2 u hu k
    have e2 := eig_X HX HZ ab'.1 ab'.2 w hw k
    have key := qinner_pauliX (HX k) ((pauliX ab.1 * pauliZ ab.2) *ᵥ u)
      ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ w)
    rw [e1, e2, qinner_smul_left, qinner_smul_right, star_sgn] at key
    have hs := sgn_ne hk
    have : (sgn ((HX *ᵥ ab.2) k) - sgn ((HX *ᵥ ab'.2) k)) *
        qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ u) ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ w) = 0 := by
      rw [sub_mul, key, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)

private lemma filt_single (ab : F2Vec M × F2Vec M) (hab : ab ∈ repSet HX HZ) :
    (repSet HX HZ).filter (fun ab' => HZ *ᵥ ab'.1 = HZ *ᵥ ab.1 ∧ HX *ᵥ ab'.2 = HX *ᵥ ab.2) =
      {ab} := by
  ext ab'
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact repSet_unique HX HZ ab' ab h1 hab h2 h3
  · rintro rfl
    exact ⟨hab, rfl, rfl⟩

end Decoding

section WPrime

variable (C : CodeSetup)

private lemma G_HX_row (k : Fin C.cX) : C.G *ᵥ C.HX k = 0 := by
  rw [← HXt_single C.HX k, G_HXt]

private lemma codeBasis_inCode (x : F2Vec C.B) : InCode C.HX C.HZ (codeBasis C.HX C.HZ C.G x) := by
  constructor
  · intro k
    funext y
    rw [pauliX_mulVec, codeBasis_apply, codeBasis_apply, mulVec_add, mulVec_add,
      css_HZ_HX C.HX C.HZ C.css k, G_HX_row, add_zero, add_zero]
  · intro k
    funext y
    rw [pauliZ_mulVec, codeBasis_apply]
    by_cases h : C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x
    · have h0 : C.HZ k ⬝ᵥ y = 0 := by
        have := congrFun h.1 k
        simpa [mulVec] using this
      rw [h0, sgn_zero', one_mul]
    · rw [if_neg h, Complex.ofReal_zero, mul_zero]

private noncomputable def syn (ab : F2Vec C.M × F2Vec C.M) : F2Vec C.cZ × F2Vec C.cX :=
  (C.HZ *ᵥ ab.1, C.HX *ᵥ ab.2)

private lemma decoding_apply (ab : F2Vec C.M × F2Vec C.M) (hab : ab ∈ repSet C.HX C.HZ)
    (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    decodingMap C.HX C.HZ C.G *ᵥ ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) =
      fun xs => if xs.2 = syn C ab then qinner (codeBasis C.HX C.HZ C.G xs.1) η else 0 := by
  funext xs
  show ∑ y, decodingMap C.HX C.HZ C.G xs y * ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) y = _
  simp only [decodingMap, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hq : ∀ ab' : F2Vec C.M × F2Vec C.M,
      ∑ y, star (((pauliX ab'.1 * pauliZ ab'.2) *ᵥ codeBasis C.HX C.HZ C.G xs.1) y) *
        ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) y =
      qinner ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ codeBasis C.HX C.HZ C.G xs.1)
        ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) := fun _ => rfl
  simp_rw [hq]
  by_cases hs : xs.2 = syn C ab
  · rw [if_pos hs]
    have hf : (repSet C.HX C.HZ).filter
        (fun ab' => C.HZ *ᵥ ab'.1 = xs.2.1 ∧ C.HX *ᵥ ab'.2 = xs.2.2) = {ab} := by
      rw [hs]
      exact filt_single C.HX C.HZ ab hab
    rw [hf, Finset.sum_singleton, qinner_XZ_XZ]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero (fun ab' hab' => ?_)
    simp only [Finset.mem_filter] at hab'
    apply orth_syn C.HX C.HZ ab' ab _ _ (codeBasis_inCode C xs.1) hη
    rintro ⟨h1, h2⟩
    apply hs
    simp only [syn]
    rw [← h1, ← h2, hab'.2.1, hab'.2.2]

private lemma mid_apply (L : Matrix (F2Vec C.B) (F2Vec C.B) ℂ) (s0 : F2Vec C.cZ × F2Vec C.cX)
    (θ : F2Vec C.B → ℂ) :
    (Matrix.of fun (xs xs' : F2Vec C.B × F2Vec C.cZ × F2Vec C.cX) =>
        L xs.1 xs'.1 * if xs.2 = xs'.2 then 1 else 0) *ᵥ
      (fun xs => if xs.2 = s0 then θ xs.1 else 0) =
      fun xs => if xs.2 = s0 then (L *ᵥ θ) xs.1 else 0 := by
  funext xs
  simp only [mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp only
  by_cases hs : xs.2 = s0
  · rw [if_pos hs]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Finset.sum_eq_single s0]
    · simp [hs]
    · intro s _ hne; simp [hne, hs, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hs]
    refine Finset.sum_eq_zero (fun x' _ => Finset.sum_eq_zero (fun s _ => ?_))
    by_cases h1 : xs.2 = s
    · subst h1; simp [hs]
    · simp [h1]

private lemma decodingT_apply (ab : F2Vec C.M × F2Vec C.M) (hab : ab ∈ repSet C.HX C.HZ)
    (ζ : F2Vec C.B → ℂ) :
    (decodingMap C.HX C.HZ C.G)ᴴ *ᵥ (fun xs => if xs.2 = syn C ab then ζ xs.1 else 0) =
      (pauliX ab.1 * pauliZ ab.2) *ᵥ (∑ x, ζ x • codeBasis C.HX C.HZ C.G x) := by
  funext y
  show ∑ xs, (decodingMap C.HX C.HZ C.G)ᴴ y xs * (if xs.2 = syn C ab then ζ xs.1 else 0) = _
  simp only [conjTranspose_apply, decodingMap, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp only
  have hinner : ∀ x : F2Vec C.B, ∑ s : F2Vec C.cZ × F2Vec C.cX,
      star (∑ ab' ∈ (repSet C.HX C.HZ).filter
          (fun ab' => C.HZ *ᵥ ab'.1 = s.1 ∧ C.HX *ᵥ ab'.2 = s.2),
        star (((pauliX ab'.1 * pauliZ ab'.2) *ᵥ codeBasis C.HX C.HZ C.G x) y)) *
        (if s = syn C ab then ζ x else 0) =
      ((pauliX ab.1 * pauliZ ab.2) *ᵥ codeBasis C.HX C.HZ C.G x) y * ζ x := by
    intro x
    rw [Finset.sum_eq_single (syn C ab)]
    · rw [if_pos rfl]
      have hf : (repSet C.HX C.HZ).filter
          (fun ab' => C.HZ *ᵥ ab'.1 = (syn C ab).1 ∧ C.HX *ᵥ ab'.2 = (syn C ab).2) = {ab} :=
        filt_single C.HX C.HZ ab hab
      rw [hf, Finset.sum_singleton, star_star]
    · intro s _ hne; rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

end WPrime

section Decoders

variable (C : CodeSetup)

private lemma Wprime_apply (W : PauliBasis) (f : F2Vec C.B → ZMod 2)
    (ab : F2Vec C.M × F2Vec C.M) (hab : ab ∈ repSet C.HX C.HZ)
    (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    obsWPrime C.HX C.HZ C.G W f *ᵥ ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) =
      (pauliX ab.1 * pauliZ ab.2) *ᵥ (∑ x, ((obsW C.B W f) *ᵥ
        (fun x' => qinner (codeBasis C.HX C.HZ C.G x') η)) x • codeBasis C.HX C.HZ C.G x) := by
  unfold obsWPrime
  rw [← mulVec_mulVec, ← mulVec_mulVec, decoding_apply C ab hab η hη]
  rw [mid_apply C (obsW C.B W f) (syn C ab) (fun x' => qinner (codeBasis C.HX C.HZ C.G x') η)]
  rw [decodingT_apply C ab hab]

/-- Lemma 6.4: low-weight elements of `ker H_W` are stabilizers, hence are annihilated by the
logical matrix `K` with `K H_{W'}ᵀ = 0`. -/
private lemma low_ker_in_stab {c c' M B : ℕ} (HW : Matrix (Fin c) (Fin M) (ZMod 2))
    (HW' : Matrix (Fin c') (Fin M) (ZMod 2)) (K : Matrix (Fin B) (Fin M) (ZMod 2))
    (hK : ∀ y, K *ᵥ (HW'ᵀ *ᵥ y) = 0) (w : F2Vec M) (hw0 : HW *ᵥ w = 0)
    (hlt : ((hw w : ℕ) : ℕ∞) < dqW HW HW') : K *ᵥ w = 0 := by
  by_contra hne
  have hnot : w ∉ Set.range (fun y => HW'ᵀ *ᵥ y) := by
    rintro ⟨y, rfl⟩; exact hne (hK y)
  have : dqW HW HW' ≤ (hw w : ℕ∞) := iInf₂_le w ⟨hw0, hnot⟩
  exact absurd hlt (not_lt.mpr this)

/-- Lemma 6.5 (via Fact 2.19): the decoder recovers the logical value of low-weight corruptions. -/
private lemma decoder_logical {c c' M BW B : ℕ} (HW : Matrix (Fin c) (Fin M) (ZMod 2))
    (HW' : Matrix (Fin c') (Fin M) (ZMod 2)) (E : Matrix (Fin M) (Fin BW) (ZMod 2))
    (D : F2Vec M → F2Vec BW) (ηW : ℝ) (hloc : IsLocalDecoder HW HW' E D ηW)
    (hgen : IsGenerator HW E) (K : Matrix (Fin B) (Fin M) (ZMod 2))
    (hK : ∀ y, K *ᵥ (HW'ᵀ *ᵥ y) = 0) (p : F2Vec M) (hp : BelowEtaD ηW (dqW HW HW') (hw p))
    (v : F2Vec BW) : K *ᵥ (E *ᵥ D (E *ᵥ v + p)) = K *ᵥ (E *ᵥ v) := by
  have hbound := hloc.2 p v hp
  set w := E *ᵥ v + E *ᵥ D (E *ᵥ v + p) with hwdef
  have hw0 : HW *ᵥ w = 0 := by rw [hwdef, mulVec_add, hgen.1, hgen.1, add_zero]
  have hlt : ((hw w : ℕ) : ℕ∞) < dqW HW HW' := by
    by_contra hge
    push_neg at hge
    have h1 : ((dqW HW HW' : ℕ∞) : ENNReal) ≤ ((hw w : ℕ) : ENNReal) := by exact_mod_cast hge
    have h2 : ENNReal.ofReal ηW * ((dqW HW HW' : ℕ∞) : ENNReal) ≤
        ENNReal.ofReal ηW * ((hw w : ℕ) : ENNReal) := by gcongr
    have h3 : ENNReal.ofReal ηW * ((hw w : ℕ) : ENNReal) ≤ ENNReal.ofReal (hw p) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hloc.1.le]
      apply ENNReal.ofReal_le_ofReal
      have := hbound
      rw [le_div_iff₀ hloc.1] at this
      linarith
    have := hp
    unfold BelowEtaD at this
    exact absurd (lt_of_lt_of_le this (h2.trans h3)) (lt_irrefl _)
  have hKw := low_ker_in_stab HW HW' K hK w hw0 hlt
  rw [hwdef, mulVec_add] at hKw
  have := congrArg (· + K *ᵥ (E *ᵥ D (E *ᵥ v + p))) hKw
  simp only [add_assoc, F2_add_self, add_zero, zero_add] at this
  exact this.symm

end Decoders

section LowWeight

variable (C : CodeSetup)

private lemma pauliWt_le_wtCent {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (ab : F2Vec M × F2Vec M) (hab : ab ∈ repSet HX HZ) :
    pauliWt ab.1 ab.2 ≤ wtCent HX HZ ab.1 ab.2 := by
  unfold wtCent
  apply le_csInf
  · exact ⟨_, 0, 0, mulVec_zero _, mulVec_zero _, rfl⟩
  rintro k ⟨a', b', hb', ha', rfl⟩
  unfold repSet at hab
  rw [Finset.mem_filter] at hab
  have := hab.2 (ab.1 + a') (ab.2 + b') (by rw [mulVec_add, ha', add_zero])
    (by rw [mulVec_add, hb', add_zero])
  omega

private lemma hw_le_pauliWt_left {M : ℕ} (a b : F2Vec M) : hw a ≤ pauliWt a b := by
  unfold hw pauliWt
  apply Finset.card_le_card
  intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl

private lemma hw_le_pauliWt_right {M : ℕ} (a b : F2Vec M) : hw b ≤ pauliWt a b := by
  unfold hw pauliWt
  apply Finset.card_le_card
  intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr

private lemma belowEtaD_mono {η η' : ℝ} {d d' : ℕ∞} {t t' : ℝ} (h : BelowEtaD η d t)
    (hη : η ≤ η') (hd : d ≤ d') (ht : t' ≤ t) : BelowEtaD η' d' t' := by
  unfold BelowEtaD at *
  calc ENNReal.ofReal t' ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ht
    _ < ENNReal.ofReal η * (d : ENNReal) := h
    _ ≤ ENNReal.ofReal η' * (d' : ENNReal) := by
        gcongr

private lemma low_a (ab : F2Vec C.M × F2Vec C.M) (hab : ab ∈ repSet C.HX C.HZ)
    (hlow : BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2)) :
    BelowEtaD C.ηZ (dqW C.HZ C.HX) (hw ab.1) := by
  apply belowEtaD_mono hlow (min_le_right _ _) (min_le_right _ _)
  have h1 := pauliWt_le_wtCent C.HX C.HZ ab hab
  have h2 := hw_le_pauliWt_left ab.1 ab.2
  exact_mod_cast h2.trans h1

private lemma low_b (ab : F2Vec C.M × F2Vec C.M) (hab : ab ∈ repSet C.HX C.HZ)
    (hlow : BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2)) :
    BelowEtaD C.ηX (dqW C.HX C.HZ) (hw ab.2) := by
  apply belowEtaD_mono hlow (min_le_left _ _) (min_le_left _ _)
  have h1 := pauliWt_le_wtCent C.HX C.HZ ab hab
  have h2 := hw_le_pauliWt_right ab.1 ab.2
  exact_mod_cast h2.trans h1

end LowWeight

section CaseZ

variable (C : CodeSetup)

private lemma phaseOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ZMod 2) (v : ι → ℂ)
    (y : ι) : (phaseOp g *ᵥ v) y = sgn (g y) * v y := by
  rw [phaseOp, mulVec_diagonal]

private lemma Wdd_Z (f : F2Vec C.B → ZMod 2) (ab : F2Vec C.M × F2Vec C.M)
    (hab : ab ∈ repSet C.HX C.HZ) (hlow : BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2))
    (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    C.obsWDoublePrime PauliBasis.Z f *ᵥ ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) =
      (pauliX ab.1 * pauliZ ab.2) *ᵥ (phaseOp (fun z => f (C.G *ᵥ z)) *ᵥ η) := by
  have hW : C.obsWDoublePrime PauliBasis.Z f =
      phaseOp (fun w => f (C.G *ᵥ (C.EZ *ᵥ C.DZ w))) := by
    simp only [CodeSetup.obsWDoublePrime, basisChange, conjTranspose_one, one_mul, mul_one]
    rfl
  rw [hW]
  funext y
  rw [phaseOp_apply, phi_apply, phi_apply, phaseOp_apply]
  by_cases hη0 : η (y + ab.1) = 0
  · simp [hη0]
  · have hz := code_support C.HX C.HZ η hη (y + ab.1) hη0
    obtain ⟨u, hu⟩ := C.genZ.2.2 (y + ab.1) hz
    have hy : y = C.EZ *ᵥ u + ab.1 := by rw [hu, add_assoc, F2_add_self, add_zero]
    have hdec := decoder_logical C.HZ C.HX C.EZ C.DZ C.ηZ C.locZ C.genZ C.G (G_HXt C) ab.1
      (low_a C ab hab hlow) u
    have hg : f (C.G *ᵥ (C.EZ *ᵥ C.DZ y)) = f (C.G *ᵥ (y + ab.1)) := by
      conv_lhs => rw [hy]
      rw [hdec, hu]
    rw [hg]
    ring

private lemma ZfG_expand (f : F2Vec C.B → ZMod 2) (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    phaseOp (fun z => f (C.G *ᵥ z)) *ᵥ η =
      ∑ x, ((obsW C.B PauliBasis.Z f) *ᵥ
        (fun x' => qinner (codeBasis C.HX C.HZ C.G x') η)) x • codeBasis C.HX C.HZ C.G x := by
  have hO : obsW C.B PauliBasis.Z f = phaseOp f := by
    simp only [obsW, basisChange, one_mul, mul_one]
  rw [hO]
  conv_lhs => rw [completeness C η hη]
  rw [mulVec_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mulVec_smul, phaseOp_apply]
  have he : phaseOp (fun z => f (C.G *ᵥ z)) *ᵥ codeBasis C.HX C.HZ C.G x =
      sgn (f x) • codeBasis C.HX C.HZ C.G x := by
    funext y
    rw [phaseOp_apply, Pi.smul_apply, smul_eq_mul, codeBasis_apply]
    by_cases h : C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x
    · rw [if_pos h, h.2]
    · rw [if_neg h]; simp
  rw [he, smul_smul, mul_comm]

end CaseZ

section Hadamard

private lemma hadamard_apply {n : ℕ} (v : QVec n) (w : F2Vec n) :
    (hadamardN n *ᵥ v) w = (((Real.sqrt (2 ^ n) : ℝ) : ℂ))⁻¹ * ∑ y, sgn (w ⬝ᵥ y) * v y := by
  simp only [hadamardN, mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

private lemma hadamard_conjTranspose (n : ℕ) : (hadamardN n)ᴴ = hadamardN n := by
  ext y x
  simp only [conjTranspose_apply, hadamardN, Matrix.of_apply, star_div₀, star_sgn,
    Complex.star_def, Complex.conj_ofReal]
  rw [dotProduct_comm]

private lemma hadamard_hadamard {n : ℕ} (v : QVec n) : hadamardN n *ᵥ (hadamardN n *ᵥ v) = v := by
  funext w
  rw [hadamard_apply]
  simp_rw [hadamard_apply]
  set c : ℂ := (((Real.sqrt (2 ^ n) : ℝ) : ℂ))⁻¹ with hc
  have step : ∑ y, sgn (w ⬝ᵥ y) * (c * ∑ z, sgn (y ⬝ᵥ z) * v z) =
      c * ∑ z, v z * ∑ y, sgn ((w + z) ⬝ᵥ y) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [add_dotProduct, sgn_add, dotProduct_comm y z]; ring
  rw [step]
  simp_rw [char_sum]
  rw [Finset.sum_eq_single w]
  · rw [F2_add_self, if_pos rfl, hc]
    have hs : (Real.sqrt (2 ^ n) : ℝ) ^ 2 = 2 ^ n := Real.sq_sqrt (by positivity)
    have hs0 : (Real.sqrt (2 ^ n) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have : ((((Real.sqrt (2 ^ n) : ℝ) : ℂ))⁻¹ * (((Real.sqrt (2 ^ n) : ℝ) : ℂ))⁻¹) * (2 : ℂ) ^ n
        = 1 := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← sq, hs]; push_cast; field_simp
    linear_combination (v w) * this
  · intro z _ hz
    have : w + z ≠ 0 := by
      intro h; apply hz
      have := congrArg (· + z) h
      simp only [add_assoc, F2_add_self, add_zero, zero_add] at this
      exact this.symm
    rw [if_neg this]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hadamard_X {n : ℕ} (a : F2Vec n) (v : QVec n) :
    hadamardN n *ᵥ (pauliX a *ᵥ v) = pauliZ a *ᵥ (hadamardN n *ᵥ v) := by
  funext w
  rw [hadamard_apply, pauliZ_mulVec, hadamard_apply]
  simp_rw [pauliX_mulVec]
  have : ∑ y, sgn (w ⬝ᵥ y) * v (y + a) = ∑ y, sgn (w ⬝ᵥ (y + a)) * v y := by
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun y => ?_)
    simp only [Equiv.coe_addRight, add_assoc, F2_add_self, add_zero]
  rw [this, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [dotProduct_add, sgn_add, dotProduct_comm w a]; ring

private lemma hadamard_Z {n : ℕ} (b : F2Vec n) (v : QVec n) :
    hadamardN n *ᵥ (pauliZ b *ᵥ v) = pauliX b *ᵥ (hadamardN n *ᵥ v) := by
  funext w
  rw [hadamard_apply, pauliX_mulVec, hadamard_apply]
  simp_rw [pauliZ_mulVec]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [add_dotProduct, sgn_add]; ring

end Hadamard

section Cosets

private noncomputable def Rfin {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2)) : Finset (F2Vec n) :=
  Finset.univ.image (fun c => A *ᵥ c)

private lemma mem_Rfin {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2)) (v : F2Vec n) :
    v ∈ Rfin A ↔ ∃ c, A *ᵥ c = v := by
  simp [Rfin]

private lemma card_Rfin {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2)) :
    (Rfin A).card = 2 ^ A.rank := by
  classical
  have h1 : Rfin A = (LinearMap.range A.mulVecLin : Set (F2Vec n)).toFinset := by
    ext v
    rw [mem_Rfin, Set.mem_toFinset]
    simp
  rw [h1, Set.toFinset_card]
  have := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range A.mulVecLin)
  rw [ZMod.card] at this
  have hr : A.rank = Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := rfl
  rw [hr, ← this]
  exact Fintype.card_congr (Equiv.refl _)

private lemma char_sum_R {n k : ℕ} (A : Matrix (Fin n) (Fin k) (ZMod 2)) (w : F2Vec n) :
    ∑ r ∈ Rfin A, sgn (w ⬝ᵥ r) = if Aᵀ *ᵥ w = 0 then ((Rfin A).card : ℂ) else 0 := by
  have hdot : ∀ c, w ⬝ᵥ (A *ᵥ c) = (Aᵀ *ᵥ w) ⬝ᵥ c := by
    intro c; rw [dotProduct_mulVec, ← mulVec_transpose]
  split_ifs with h
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    obtain ⟨c, rfl⟩ := (mem_Rfin A r).mp hr
    rw [hdot, h, zero_dotProduct, sgn_zero']; simp
  · obtain ⟨j, hj⟩ : ∃ j, (Aᵀ *ᵥ w) j ≠ 0 := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    have hj1 : (Aᵀ *ᵥ w) j = 1 := (zmod2_cases _).resolve_left hj
    set r0 := A *ᵥ (Pi.single j 1 : F2Vec k) with hr0
    have hr0w : w ⬝ᵥ r0 = 1 := by rw [hr0, hdot, dot_single, hj1]
    have hmem : ∀ r ∈ Rfin A, r + r0 ∈ Rfin A := by
      intro r hr
      obtain ⟨c, rfl⟩ := (mem_Rfin A r).mp hr
      exact (mem_Rfin A _).mpr ⟨c + Pi.single j 1, by rw [mulVec_add]⟩
    have key : ∑ r ∈ Rfin A, sgn (w ⬝ᵥ r) = ∑ r ∈ Rfin A, -sgn (w ⬝ᵥ r) := by
      refine Finset.sum_nbij' (fun r => r + r0) (fun r => r + r0) hmem hmem
        (fun r _ => by simp [add_assoc, F2_add_self]) (fun r _ => by simp [add_assoc, F2_add_self])
        (fun r _ => ?_)
      rw [dotProduct_add, hr0w, sgn_add, sgn_one']; ring
    rw [Finset.sum_neg_distrib] at key
    have : (2 : ℂ) * ∑ r ∈ Rfin A, sgn (w ⬝ᵥ r) = 0 := by linear_combination key
    simpa using this

end Cosets

section HadamardCode

variable (C : CodeSetup)

private lemma Tset_eq (x : F2Vec C.B) :
    Tset C x = (Rfin C.HXᵀ).image (fun r => C.Fᵀ *ᵥ x + r) := by
  ext y
  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_Rfin]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, x', hy⟩ := decomp_Z C y h1
    have hx' : x' = x := by
      rw [← h2, hy, mulVec_add, G_HXt, GFt, zero_add]
    exact ⟨C.HXᵀ *ᵥ c, ⟨c, rfl⟩, by rw [hy, hx', add_comm]⟩
  · rintro ⟨r, ⟨c, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mulVec_add, HZ_Ft, css_HZ_HXt C.HX C.HZ C.css, add_zero]
    · rw [mulVec_add, GFt, G_HXt, add_zero]

private lemma card_Tset (x : F2Vec C.B) : (Tset C x).card = 2 ^ C.HX.rank := by
  rw [Tset_eq, Finset.card_image_of_injective _ (add_right_injective _), card_Rfin,
    Matrix.rank_transpose]

private noncomputable def Tdset (x : F2Vec C.B) : Finset (F2Vec C.M) :=
  Finset.univ.filter (fun w => C.HX *ᵥ w = 0 ∧ C.F *ᵥ w = x)

private lemma Tdset_eq (x : F2Vec C.B) :
    Tdset C x = (Rfin C.HZᵀ).image (fun r => C.Gᵀ *ᵥ x + r) := by
  ext y
  simp only [Tdset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_Rfin]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, x', hy⟩ := decomp_X C y h1
    have hx' : x' = x := by
      rw [← h2, hy, mulVec_add, F_HZt, FGt, zero_add]
    exact ⟨C.HZᵀ *ᵥ c, ⟨c, rfl⟩, by rw [hy, hx', add_comm]⟩
  · rintro ⟨r, ⟨c, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mulVec_add, HX_Gt, HX_HZt, add_zero]
    · rw [mulVec_add, FGt, F_HZt, add_zero]

private lemma card_Tdset (x : F2Vec C.B) : (Tdset C x).card = 2 ^ C.HZ.rank := by
  rw [Tdset_eq, Finset.card_image_of_injective _ (add_right_injective _), card_Rfin,
    Matrix.rank_transpose]

/-- The dual (`X`-basis) logical basis vectors. -/
private noncomputable def dualBasis (x : F2Vec C.B) : QVec C.M :=
  fun w => if C.HX *ᵥ w = 0 ∧ C.F *ᵥ w = x then
    ((Real.sqrt ((Tdset C x).card : ℝ))⁻¹ : ℝ) else 0

private lemma scalar_id (rX rZ B M : ℕ) (h : rX + rZ + B = M) :
    (Real.sqrt (2 ^ M))⁻¹ * (Real.sqrt ((2 : ℝ) ^ rX))⁻¹ * (2 : ℝ) ^ rX =
      (Real.sqrt (2 ^ B))⁻¹ * (Real.sqrt ((2 : ℝ) ^ rZ))⁻¹ := by
  have hM : Real.sqrt ((2 : ℝ) ^ M) =
      Real.sqrt ((2 : ℝ) ^ rX) * Real.sqrt ((2 : ℝ) ^ rZ) * Real.sqrt ((2 : ℝ) ^ B) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← pow_add, ← pow_add, h]
  have hX : (2 : ℝ) ^ rX = Real.sqrt ((2 : ℝ) ^ rX) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [hM]
  set a := Real.sqrt ((2 : ℝ) ^ rX) with ha
  set b := Real.sqrt ((2 : ℝ) ^ rZ) with hb
  set c := Real.sqrt ((2 : ℝ) ^ B) with hc
  have h1 : a ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : b ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : c ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hX]
  field_simp

private lemma dot_Ft (w : F2Vec C.M) (x : F2Vec C.B) : w ⬝ᵥ (C.Fᵀ *ᵥ x) = (C.F *ᵥ w) ⬝ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma dot_Gt (w : F2Vec C.M) (x : F2Vec C.B) : w ⬝ᵥ (C.Gᵀ *ᵥ x) = (C.G *ᵥ w) ⬝ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma hadamard_codeBasis (x : F2Vec C.B) :
    hadamardN C.M *ᵥ codeBasis C.HX C.HZ C.G x =
      ∑ x', hadamardN C.B x' x • dualBasis C x' := by
  funext w
  rw [hadamard_apply, Finset.sum_apply]
  obtain ⟨hd, -, -⟩ := dim_facts C
  have hcT : ((Tset C x).card : ℝ) = 2 ^ C.HX.rank := by exact_mod_cast card_Tset C x
  have hT : ∀ y, codeBasis C.HX C.HZ C.G x y =
      if y ∈ Tset C x then (((Real.sqrt ((2 : ℝ) ^ C.HX.rank))⁻¹ : ℝ) : ℂ) else 0 := by
    intro y
    have hmem : y ∈ Tset C x ↔ (C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x) := by simp [Tset]
    rw [codeBasis_apply, hcT]
    by_cases h : C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x
    · rw [if_pos h, if_pos (hmem.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hmem.mp h')), Complex.ofReal_zero]
  simp_rw [hT, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Tset_eq,
    Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
  simp_rw [dotProduct_add, sgn_add, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul, char_sum_R, transpose_transpose, dot_Ft]
  have hcR : ((Rfin C.HXᵀ).card : ℂ) = 2 ^ C.HX.rank := by
    rw [card_Rfin, Matrix.rank_transpose]; push_cast; ring
  by_cases hw : C.HX *ᵥ w = 0
  · rw [if_pos hw]
    rw [Finset.sum_eq_single (C.F *ᵥ w)]
    · simp only [Pi.smul_apply, smul_eq_mul, hadamardN, Matrix.of_apply]
      unfold dualBasis
      rw [if_pos ⟨hw, rfl⟩]
      have hcTd : ((Tdset C (C.F *ᵥ w)).card : ℝ) = 2 ^ C.HZ.rank := by
        exact_mod_cast card_Tdset C (C.F *ᵥ w)
      rw [hcTd, hcR]
      have key := scalar_id C.HX.rank C.HZ.rank C.B C.M hd
      have : (((Real.sqrt (2 ^ C.M) : ℝ) : ℂ))⁻¹ * (sgn ((C.F *ᵥ w) ⬝ᵥ x) *
          ((2 : ℂ) ^ C.HX.rank * (((Real.sqrt ((2 : ℝ) ^ C.HX.rank))⁻¹ : ℝ) : ℂ))) =
          sgn ((C.F *ᵥ w) ⬝ᵥ x) * ((((Real.sqrt (2 ^ C.M))⁻¹ *
            (Real.sqrt ((2 : ℝ) ^ C.HX.rank))⁻¹ * (2 : ℝ) ^ C.HX.rank : ℝ)) : ℂ) := by
        push_cast; ring
      rw [this, key, dotProduct_comm (C.F *ᵥ w) x]
      push_cast
      ring
    · intro x' _ hx'
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold dualBasis
      rw [if_neg (fun h => hx' h.2.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hw]
    simp only [mul_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun x' _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold dualBasis
    rw [if_neg (fun h => hw h.1), mul_zero]

private lemma hadamard_dualBasis (x' : F2Vec C.B) :
    hadamardN C.M *ᵥ dualBasis C x' =
      ∑ x, hadamardN C.B x x' • codeBasis C.HX C.HZ C.G x := by
  funext y
  rw [hadamard_apply, Finset.sum_apply]
  obtain ⟨hd, -, -⟩ := dim_facts C
  have hcT : ((Tdset C x').card : ℝ) = 2 ^ C.HZ.rank := by exact_mod_cast card_Tdset C x'
  have hT : ∀ w, dualBasis C x' w =
      if w ∈ Tdset C x' then (((Real.sqrt ((2 : ℝ) ^ C.HZ.rank))⁻¹ : ℝ) : ℂ) else 0 := by
    intro w
    have hmem : w ∈ Tdset C x' ↔ (C.HX *ᵥ w = 0 ∧ C.F *ᵥ w = x') := by simp [Tdset]
    unfold dualBasis
    rw [hcT]
    by_cases h : C.HX *ᵥ w = 0 ∧ C.F *ᵥ w = x'
    · rw [if_pos h, if_pos (hmem.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hmem.mp h'))]
  simp_rw [hT, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Tdset_eq,
    Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
  simp_rw [dotProduct_add, sgn_add, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul, char_sum_R, transpose_transpose, dot_Gt]
  have hcR : ((Rfin C.HZᵀ).card : ℂ) = 2 ^ C.HZ.rank := by
    rw [card_Rfin, Matrix.rank_transpose]; push_cast; ring
  by_cases hw : C.HZ *ᵥ y = 0
  · rw [if_pos hw]
    rw [Finset.sum_eq_single (C.G *ᵥ y)]
    · simp only [Pi.smul_apply, smul_eq_mul, hadamardN, Matrix.of_apply]
      rw [codeBasis_apply, if_pos ⟨hw, rfl⟩]
      have hcTd : ((Tset C (C.G *ᵥ y)).card : ℝ) = 2 ^ C.HX.rank := by
        exact_mod_cast card_Tset C (C.G *ᵥ y)
      rw [hcTd, hcR]
      have key := scalar_id C.HZ.rank C.HX.rank C.B C.M (by omega)
      have : (((Real.sqrt (2 ^ C.M) : ℝ) : ℂ))⁻¹ * (sgn ((C.G *ᵥ y) ⬝ᵥ x') *
          ((2 : ℂ) ^ C.HZ.rank * (((Real.sqrt ((2 : ℝ) ^ C.HZ.rank))⁻¹ : ℝ) : ℂ))) =
          sgn ((C.G *ᵥ y) ⬝ᵥ x') * ((((Real.sqrt (2 ^ C.M))⁻¹ *
            (Real.sqrt ((2 : ℝ) ^ C.HZ.rank))⁻¹ * (2 : ℝ) ^ C.HZ.rank : ℝ)) : ℂ) := by
        push_cast; ring
      rw [this, key]
      push_cast
      ring
    · intro x _ hx
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [codeBasis_apply, if_neg (fun h => hx h.2.symm), Complex.ofReal_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hw]
    simp only [mul_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [codeBasis_apply, if_neg (fun h => hw h.1), Complex.ofReal_zero, mul_zero]

end HadamardCode

section CaseX

variable (C : CodeSetup)

private lemma dual_support (η : QVec C.M) (hη : InCode C.HX C.HZ η) (w : F2Vec C.M)
    (hw : (hadamardN C.M *ᵥ η) w ≠ 0) : C.HX *ᵥ w = 0 := by
  funext k
  have h1 : hadamardN C.M *ᵥ η = pauliZ (C.HX k) *ᵥ (hadamardN C.M *ᵥ η) := by
    conv_lhs => rw [← hη.1 k]
    rw [hadamard_X]
  have h2 := congrFun h1 w
  rw [pauliZ_mulVec] at h2
  have h3 : sgn (C.HX k ⬝ᵥ w) = 1 := by
    have := mul_right_cancel₀ hw (h2.symm.trans (one_mul _).symm)
    exact this
  rcases zmod2_cases (C.HX k ⬝ᵥ w) with h | h
  · exact h
  · rw [h, sgn_one'] at h3; norm_num at h3

private lemma Wdd_X (f : F2Vec C.B → ZMod 2) (ab : F2Vec C.M × F2Vec C.M)
    (hab : ab ∈ repSet C.HX C.HZ) (hlow : BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2))
    (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    C.obsWDoublePrime PauliBasis.X f *ᵥ ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) =
      (pauliX ab.1 * pauliZ ab.2) *ᵥ (hadamardN C.M *ᵥ
        (phaseOp (fun z => f (C.F *ᵥ z)) *ᵥ (hadamardN C.M *ᵥ η))) := by
  have hW : C.obsWDoublePrime PauliBasis.X f =
      hadamardN C.M * phaseOp (fun w => f (C.F *ᵥ (C.EX *ᵥ C.DX w))) * hadamardN C.M := by
    simp only [CodeSetup.obsWDoublePrime, basisChange, hadamard_conjTranspose]
    rfl
  rw [hW, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hadamard_X, hadamard_Z]
  have hmid : phaseOp (fun w => f (C.F *ᵥ (C.EX *ᵥ C.DX w))) *ᵥ
      (pauliZ ab.1 *ᵥ (pauliX ab.2 *ᵥ (hadamardN C.M *ᵥ η))) =
      pauliZ ab.1 *ᵥ (pauliX ab.2 *ᵥ (phaseOp (fun z => f (C.F *ᵥ z)) *ᵥ
        (hadamardN C.M *ᵥ η))) := by
    funext w
    rw [phaseOp_apply, pauliZ_mulVec, pauliX_mulVec, pauliZ_mulVec, pauliX_mulVec, phaseOp_apply]
    by_cases h0 : (hadamardN C.M *ᵥ η) (w + ab.2) = 0
    · simp [h0]
    · have hz := dual_support C η hη (w + ab.2) h0
      obtain ⟨u, hu⟩ := C.genX.2.2 (w + ab.2) hz
      have hy : w = C.EX *ᵥ u + ab.2 := by rw [hu, add_assoc, F2_add_self, add_zero]
      have hdec := decoder_logical C.HX C.HZ C.EX C.DX C.ηX C.locX C.genX C.F (F_HZt C) ab.2
        (low_b C ab hab hlow) u
      have hg : f (C.F *ᵥ (C.EX *ᵥ C.DX w)) = f (C.F *ᵥ (w + ab.2)) := by
        conv_lhs => rw [hy]
        rw [hdec, hu]
      rw [hg]
      ring
  rw [hmid, hadamard_Z, hadamard_X, mulVec_mulVec]

private lemma XfF_expand (f : F2Vec C.B → ZMod 2) (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    hadamardN C.M *ᵥ (phaseOp (fun z => f (C.F *ᵥ z)) *ᵥ (hadamardN C.M *ᵥ η)) =
      ∑ x, ((obsW C.B PauliBasis.X f) *ᵥ
        (fun x' => qinner (codeBasis C.HX C.HZ C.G x') η)) x • codeBasis C.HX C.HZ C.G x := by
  set O : Matrix (F2Vec C.B) (F2Vec C.B) ℂ := obsW C.B PauliBasis.X f with hO
  have hOe : ∀ x x0, O x x0 = ∑ x', hadamardN C.B x x' * sgn (f x') * hadamardN C.B x' x0 := by
    intro x x0
    simp only [hO, obsW, basisChange, phaseOp]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  -- action on a single basis vector
  have hbasis : ∀ x0, hadamardN C.M *ᵥ (phaseOp (fun z => f (C.F *ᵥ z)) *ᵥ
      (hadamardN C.M *ᵥ codeBasis C.HX C.HZ C.G x0)) =
      ∑ x, O x x0 • codeBasis C.HX C.HZ C.G x := by
    intro x0
    rw [hadamard_codeBasis, mulVec_sum]
    have hd : ∀ x', phaseOp (fun z => f (C.F *ᵥ z)) *ᵥ (hadamardN C.B x' x0 • dualBasis C x') =
        (hadamardN C.B x' x0 * sgn (f x')) • dualBasis C x' := by
      intro x'
      rw [mulVec_smul, ← smul_smul]
      congr 1
      funext w
      rw [phaseOp_apply, Pi.smul_apply, smul_eq_mul]
      unfold dualBasis
      by_cases h : C.HX *ᵥ w = 0 ∧ C.F *ᵥ w = x'
      · rw [if_pos h, h.2]
      · rw [if_neg h]; simp
    simp_rw [hd]
    rw [mulVec_sum]
    simp_rw [mulVec_smul, hadamard_dualBasis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hOe, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    congr 1
    ring
  conv_lhs => rw [completeness C η hη]
  rw [mulVec_sum, mulVec_sum, mulVec_sum]
  simp_rw [mulVec_smul, hbasis, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [mulVec, dotProduct]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  congr 1
  ring

end CaseX


section Norms

private lemma nsq_phaseOp {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ZMod 2) (v : ι → ℂ) :
    nsq (phaseOp g *ᵥ v) = nsq v := by
  unfold nsq
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [phaseOp_apply, norm_mul, norm_sgn, one_mul]

private lemma qinner_mulVec_left {n : Type*} [Fintype n] (A : Matrix n n ℂ) (u w : n → ℂ) :
    qinner (A *ᵥ u) w = qinner u (Aᴴ *ᵥ w) := by
  unfold qinner
  simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

private lemma nsq_hadamard {n : ℕ} (v : QVec n) : nsq (hadamardN n *ᵥ v) = nsq v := by
  rw [nsq_eq_re_qinner, nsq_eq_re_qinner, qinner_mulVec_left, hadamard_conjTranspose,
    hadamard_hadamard]

end Norms

section Bounds

variable (C : CodeSetup)

private lemma nsq_smul' {M : ℕ} (c : ℂ) (v : QVec M) : nsq (c • v) = ‖c‖ ^ 2 * nsq v := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma inCode_smul {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (c : ℂ) {v : QVec M} (hv : InCode HX HZ v) :
    InCode HX HZ (c • v) :=
  ⟨fun k => by rw [mulVec_smul, hv.1 k], fun k => by rw [mulVec_smul, hv.2 k]⟩

private lemma nsq_Wdd (W : PauliBasis) (f : F2Vec C.B → ZMod 2) (v : QVec C.M) :
    nsq (C.obsWDoublePrime W f *ᵥ v) = nsq v := by
  cases W with
  | X =>
    simp only [CodeSetup.obsWDoublePrime, basisChange, hadamard_conjTranspose]
    rw [← mulVec_mulVec, ← mulVec_mulVec, nsq_hadamard, nsq_phaseOp, nsq_hadamard]
  | Z =>
    simp only [CodeSetup.obsWDoublePrime, basisChange, conjTranspose_one, one_mul, mul_one]
    exact nsq_phaseOp _ v

private lemma nsq_obsW (W : PauliBasis) (f : F2Vec C.B → ZMod 2) (θ : QVec C.B) :
    nsq (obsW C.B W f *ᵥ θ) = nsq θ := by
  cases W with
  | X =>
    simp only [obsW, basisChange]
    rw [← mulVec_mulVec, ← mulVec_mulVec, nsq_hadamard, nsq_phaseOp, nsq_hadamard]
  | Z =>
    simp only [obsW, basisChange, one_mul, mul_one]
    exact nsq_phaseOp _ θ

private lemma nsq_codeBasis (x : F2Vec C.B) : nsq (codeBasis C.HX C.HZ C.G x) = 1 := by
  unfold codeBasis
  have hpos : 0 < nsq (phiVec C.HX C.HZ C.G x) := by
    rw [nsq_phiVec]
    have : (0 : ℝ) < (Tset C x).card := by exact_mod_cast (Tset_nonempty C x).card_pos
    positivity
  rw [nsq_smul', norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt hpos.le]
  exact inv_mul_cancel₀ hpos.ne'

private lemma codeBasis_orth (x x' : F2Vec C.B) (h : x ≠ x') :
    qinner (codeBasis C.HX C.HZ C.G x) (codeBasis C.HX C.HZ C.G x') = 0 := by
  unfold qinner
  refine Finset.sum_eq_zero (fun y _ => ?_)
  rw [codeBasis_apply, codeBasis_apply]
  by_cases h1 : C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x
  · rw [if_neg (show ¬(C.HZ *ᵥ y = 0 ∧ C.G *ᵥ y = x') from
      fun h2 => h (h1.2.symm.trans h2.2)), Complex.ofReal_zero, mul_zero]
  · rw [if_neg h1, Complex.ofReal_zero, star_zero, zero_mul]

private lemma nsq_code_sum (c : F2Vec C.B → ℂ) :
    nsq (∑ x, c x • codeBasis C.HX C.HZ C.G x) = ∑ x, ‖c x‖ ^ 2 := by
  rw [nsq_orth_sum Finset.univ c _ (fun x _ x' _ h => codeBasis_orth C x x' h)]
  simp_rw [nsq_codeBasis, mul_one]

private lemma parseval (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    nsq η = ∑ x, ‖qinner (codeBasis C.HX C.HZ C.G x) η‖ ^ 2 := by
  conv_lhs => rw [completeness C η hη]
  exact nsq_code_sum C _

private lemma inCode_sum {ι : Type*} (s : Finset ι) (v : ι → QVec C.M)
    (hv : ∀ i ∈ s, InCode C.HX C.HZ (v i)) : InCode C.HX C.HZ (∑ i ∈ s, v i) := by
  constructor
  · intro k
    rw [mulVec_sum]
    exact Finset.sum_congr rfl (fun i hi => (hv i hi).1 k)
  · intro k
    rw [mulVec_sum]
    exact Finset.sum_congr rfl (fun i hi => (hv i hi).2 k)

private lemma term_eq (W : PauliBasis) (f : F2Vec C.B → ZMod 2) (ab : F2Vec C.M × F2Vec C.M)
    (hab : ab ∈ repSet C.HX C.HZ) (hlow : BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2))
    (η : QVec C.M) (hη : InCode C.HX C.HZ η) :
    C.obsWDoublePrime W f *ᵥ ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) =
      obsWPrime C.HX C.HZ C.G W f *ᵥ ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) := by
  cases W with
  | X =>
    rw [Wdd_X C f ab hab hlow η hη, Wprime_apply C _ f ab hab η hη, XfF_expand C f η hη]
  | Z =>
    rw [Wdd_Z C f ab hab hlow η hη, Wprime_apply C _ f ab hab η hη, ZfG_expand C f η hη]

private lemma nsq_sub_le {n : Type*} [Fintype n] (u v : n → ℂ) :
    nsq (u - v) ≤ 2 * nsq u + 2 * nsq v := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun y _ => ?_)
  simp only [Pi.sub_apply]
  have h1 := norm_sub_le (u y) (v y)
  have h2 := norm_nonneg (u y - v y)
  nlinarith [sq_nonneg (‖u y‖ - ‖v y‖), norm_nonneg (u y), norm_nonneg (v y)]

end Bounds

open Classical in
theorem solution :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (α : F2Vec C.M × F2Vec C.M → ℂ)
      (η : F2Vec C.M × F2Vec C.M → QVec C.M),
      (∀ ab ∈ repSet C.HX C.HZ, InCode C.HX C.HZ (η ab) ∧ nsq (η ab) = 1) →
      ∀ ψ : QVec C.M,
      ψ = ∑ ab ∈ repSet C.HX C.HZ, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) →
      nsq ψ = 1 → ∀ f : F2Vec C.B → ZMod 2,
      nsq (C.obsWDoublePrime W f *ᵥ ψ - obsWPrime C.HX C.HZ C.G W f *ᵥ ψ) ≤
        K₀ * ∑ ab ∈ repSet C.HX C.HZ,
          (if BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2) then 0 else ‖α ab‖ ^ 2) := by
  refine ⟨4, by norm_num, fun C W α η hη ψ hψdef hψ f => ?_⟩
  set S := repSet C.HX C.HZ with hS
  set Sh := S.filter (fun ab => ¬ BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2)) with hSh
  set φ : F2Vec C.M × F2Vec C.M → QVec C.M := fun ab => (pauliX ab.1 * pauliZ ab.2) *ᵥ η ab
    with hφ
  set βh := ∑ ab ∈ Sh, α ab • φ ab with hβh
  -- reduction to the high-weight part
  have hred : C.obsWDoublePrime W f *ᵥ ψ - obsWPrime C.HX C.HZ C.G W f *ᵥ ψ =
      C.obsWDoublePrime W f *ᵥ βh - obsWPrime C.HX C.HZ C.G W f *ᵥ βh := by
    rw [hψdef, hβh, mulVec_sum, mulVec_sum, mulVec_sum, mulVec_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, hSh, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ab hab => ?_)
    split_ifs with hlow
    · rw [mulVec_smul, mulVec_smul, term_eq C W f ab hab hlow (η ab) (hη ab hab).1, sub_self]
    · rfl
  rw [hred]
  -- orthogonality and norms of the components
  have horth : ∀ ab ∈ Sh, ∀ ab' ∈ Sh, ab ≠ ab' → qinner (φ ab) (φ ab') = 0 := by
    intro ab hab ab' hab' hne
    have hab1 := (Finset.mem_filter.mp hab).1
    have hab1' := (Finset.mem_filter.mp hab').1
    apply orth_syn C.HX C.HZ ab ab' _ _ (hη ab hab1).1 (hη ab' hab1').1
    rintro ⟨h1, h2⟩
    exact hne (repSet_unique C.HX C.HZ ab ab' hab1 hab1' h1 h2)
  have hnβ : nsq βh = ∑ ab ∈ Sh, ‖α ab‖ ^ 2 := by
    rw [hβh, nsq_orth_sum Sh α φ horth]
    refine Finset.sum_congr rfl (fun ab hab => ?_)
    have hab1 := (Finset.mem_filter.mp hab).1
    simp only [hφ]
    rw [← mulVec_mulVec, nsq_pauliX, nsq_pauliZ, (hη ab hab1).2, mul_one]
  have hW' : nsq (obsWPrime C.HX C.HZ C.G W f *ᵥ βh) = ∑ ab ∈ Sh, ‖α ab‖ ^ 2 := by
    set ζ : F2Vec C.M × F2Vec C.M → QVec C.M := fun ab =>
      ∑ x, ((obsW C.B W f) *ᵥ (fun x' => qinner (codeBasis C.HX C.HZ C.G x') (η ab))) x •
        codeBasis C.HX C.HZ C.G x with hζ
    have hζcode : ∀ ab, InCode C.HX C.HZ (ζ ab) := fun ab =>
      inCode_sum C _ _ (fun x _ => inCode_smul C.HX C.HZ _ (codeBasis_inCode C x))
    have hexp : obsWPrime C.HX C.HZ C.G W f *ᵥ βh =
        ∑ ab ∈ Sh, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ ζ ab) := by
      rw [hβh, mulVec_sum]
      refine Finset.sum_congr rfl (fun ab hab => ?_)
      have hab1 := (Finset.mem_filter.mp hab).1
      rw [mulVec_smul]
      simp only [hφ]
      rw [Wprime_apply C W f ab hab1 (η ab) (hη ab hab1).1]
    have horth' : ∀ ab ∈ Sh, ∀ ab' ∈ Sh, ab ≠ ab' →
        qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ ζ ab) ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ ζ ab') = 0 := by
      intro ab hab ab' hab' hne
      have hab1 := (Finset.mem_filter.mp hab).1
      have hab1' := (Finset.mem_filter.mp hab').1
      apply orth_syn C.HX C.HZ ab ab' _ _ (hζcode ab) (hζcode ab')
      rintro ⟨h1, h2⟩
      exact hne (repSet_unique C.HX C.HZ ab ab' hab1 hab1' h1 h2)
    rw [hexp, nsq_orth_sum Sh α _ horth']
    refine Finset.sum_congr rfl (fun ab hab => ?_)
    have hab1 := (Finset.mem_filter.mp hab).1
    rw [← mulVec_mulVec, nsq_pauliX, nsq_pauliZ, hζ]
    simp only
    rw [nsq_code_sum]
    have h1 := nsq_obsW C W f (fun x' => qinner (codeBasis C.HX C.HZ C.G x') (η ab))
    unfold nsq at h1
    rw [h1, ← parseval C (η ab) (hη ab hab1).1, (hη ab hab1).2, mul_one]
  have hb := nsq_sub_le (C.obsWDoublePrime W f *ᵥ βh) (obsWPrime C.HX C.HZ C.G W f *ᵥ βh)
  rw [nsq_Wdd, hnβ, hW'] at hb
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  have : (S.filter fun ab => ¬ BelowEtaD C.ηq C.dq (wtCent C.HX C.HZ ab.1 ab.2)) = Sh := rfl
  rw [this]
  linarith
