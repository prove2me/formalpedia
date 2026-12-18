-- Prove2me | solution 1 for RenyiGapFreeGirth.corollary_2_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:23:30.966589+00:00
-- url     : https://prove2.me/submissions/9fb6e509-2a99-4140-bdf5-9da3f5e8aa2e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter
import Theorems.hex_0b.hex_1b.Thm_RenyiGapFreeGirth_proposition_4_8
import Theorems.hex_ec.hex_d4.Thm_RenyiGapFreeGirth_proposition_5_1
import Theorems.hex_26.hex_11.Thm_RenyiGapFreeGirth_proposition_5_4
import Theorems.hex_81.hex_d6.Thm_RenyiGapFreeGirth_proposition_6_5

section sec_Glue

open Matrix
open scoped ComplexOrder

namespace G21

open RenyiGapFreeGirth

section perm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- being a permutation matrix -/
def IsPermMat (P : Matrix V V ℝ) : Prop := ∃ σ : Equiv.Perm V, P = σ.permMatrix ℝ

lemma permMatrix_apply' (σ : Equiv.Perm V) (i j : V) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

lemma IsPermMat.one : IsPermMat (1 : Matrix V V ℝ) := ⟨1, by simp⟩

lemma IsPermMat.mul {P Q : Matrix V V ℝ} (hP : IsPermMat P) (hQ : IsPermMat Q) :
    IsPermMat (P * Q) := by
  obtain ⟨σ, rfl⟩ := hP
  obtain ⟨τ, rfl⟩ := hQ
  exact ⟨τ * σ, by rw [Matrix.permMatrix_mul]⟩

lemma permMatrix_inv_mul (σ : Equiv.Perm V) :
    (σ⁻¹).permMatrix ℝ * σ.permMatrix ℝ = 1 := by
  rw [← Matrix.permMatrix_mul]; simp

lemma IsPermMat.inv_eq {P : Matrix V V ℝ} {σ : Equiv.Perm V} (h : P = σ.permMatrix ℝ) :
    P⁻¹ = (σ⁻¹).permMatrix ℝ := by
  rw [h]
  exact Matrix.inv_eq_left_inv (permMatrix_inv_mul σ)

lemma IsPermMat.inv {P : Matrix V V ℝ} (hP : IsPermMat P) : IsPermMat P⁻¹ := by
  obtain ⟨σ, h⟩ := hP
  exact ⟨σ⁻¹, IsPermMat.inv_eq h⟩

lemma IsPermMat.mul_inv {P : Matrix V V ℝ} (hP : IsPermMat P) : P * P⁻¹ = 1 := by
  obtain ⟨σ, h⟩ := hP
  rw [IsPermMat.inv_eq h, h, ← Matrix.permMatrix_mul]; simp

lemma IsPermMat.inv_mul {P : Matrix V V ℝ} (hP : IsPermMat P) : P⁻¹ * P = 1 := by
  obtain ⟨σ, h⟩ := hP
  rw [IsPermMat.inv_eq h, h, permMatrix_inv_mul]

lemma IsPermMat.orth {P : Matrix V V ℝ} (hP : IsPermMat P) :
    P ∈ Matrix.orthogonalGroup V ℝ := by
  obtain ⟨σ, rfl⟩ := hP
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_permMatrix, permMatrix_inv_mul]

lemma IsPermMat.list_prod (L : List (Matrix V V ℝ)) (hL : ∀ P ∈ L, IsPermMat P) :
    IsPermMat L.prod := by
  induction L with
  | nil => simpa using IsPermMat.one
  | cons P L ih =>
    rw [List.prod_cons]
    exact (hL P (List.mem_cons_self)).mul (ih fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ))

end perm

section word

variable {ι V : Type*} [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- the unit of a permutation matrix -/
noncomputable def unitOf (P : Matrix V V ℝ) (hP : IsPermMat P) : (Matrix V V ℝ)ˣ :=
  ⟨P, P⁻¹, hP.mul_inv, hP.inv_mul⟩

lemma wordEval_eq_lift (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w : FreeGroup ι) :
    wordEval P w = ((FreeGroup.lift fun i => unitOf (P i) (hP i)) w : Matrix V V ℝ) := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.lift_mk]
  unfold wordEval
  rw [← Units.coeHom_apply, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rcases a with ⟨i, b⟩
  cases b <;> simp [unitOf, Matrix.coe_units_inv]

lemma wordEval_mul (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w w' : FreeGroup ι) :
    wordEval P (w * w') = wordEval P w * wordEval P w' := by
  rw [wordEval_eq_lift P hP, wordEval_eq_lift P hP, wordEval_eq_lift P hP, map_mul, Units.val_mul]

lemma wordEval_one (P : ι → Matrix V V ℝ) : wordEval P (1 : FreeGroup ι) = 1 := by
  simp [wordEval, FreeGroup.toWord_one]

lemma wordEval_isPerm (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w : FreeGroup ι) :
    IsPermMat (wordEval P w) := by
  unfold wordEval
  apply IsPermMat.list_prod
  intro Q hQ
  rw [List.mem_map] at hQ
  obtain ⟨⟨i, b⟩, _, rfl⟩ := hQ
  cases b
  · exact (hP i).inv
  · exact hP i

end word

section leg

variable {k γ r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

lemma legRep_one (U : Fin k → Matrix V V ℝ) : legRep (γ := γ) (r := r) U 1 = 1 := by
  ext a b
  simp only [legRep, Pi.one_apply, wordEval_one, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h l => congrFun h l⟩

lemma legRep_mul (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x y : G k γ r) :
    legRep U (x * y) = legRep U x * legRep U y := by
  ext a b
  simp only [legRep, Pi.mul_apply, wordEval_mul U hU, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma legRep_isPerm (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x : G k γ r) :
    IsPermMat (legRep U x) := by
  have h : ∀ l, ∃ σ : Equiv.Perm V, wordEval U (x l) = σ.permMatrix ℝ :=
    fun l => wordEval_isPerm U hU (x l)
  choose σ hσ using h
  refine ⟨Equiv.piCongrRight σ, ?_⟩
  ext a b
  simp only [legRep, hσ, permMatrix_apply']
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  refine propext ⟨fun h => funext h, fun h l => ?_⟩
  have := congrFun h l
  simpa using this

/-- the tensor-leg representation as a homomorphism into the orthogonal group -/
noncomputable def piHom (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) :
    G k γ r →* Matrix.orthogonalGroup (Leg γ r → V) ℝ where
  toFun x := ⟨legRep U x, (legRep_isPerm U hU x).orth⟩
  map_one' := Subtype.ext (legRep_one U)
  map_mul' x y := Subtype.ext (legRep_mul U hU x y)

lemma piHom_apply (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x : G k γ r) :
    ((piHom U hU x : Matrix.orthogonalGroup (Leg γ r → V) ℝ) : Matrix (Leg γ r → V) (Leg γ r → V) ℝ) =
      legRep U x := rfl

lemma brOf_piHom (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) :
    brOf (piHom (γ := γ) (r := r) U hU) = branch U := rfl

end leg

section fibre

/-- the fibre permutation matrices are permutation matrices, given the coloured-neighbour
structure of Proposition 5.1 -/
lemma rawPerm_isPerm (ℓ : ℕ)
    (h2 : ∀ v : Vfib ℓ, ∀ c : Fin 256, ∃! w : Vfib ℓ,
      (fibreGraph ℓ).Adj v w ∧ colour cK v.1 w.1 = cK c) (i : Fin 128) :
    IsPermMat (rawPerm ℓ i) := by
  classical
  let cc : Vfib ℓ → Fin 256 := fun v =>
    if v.1.1 = PL.P then (⟨2 * i.val, by omega⟩ : Fin 256) else (⟨2 * i.val + 1, by omega⟩ : Fin 256)
  choose f hf huniq using fun v => h2 v (cc v)
  have hadj : ∀ v w : Vfib ℓ, (fibreGraph ℓ).Adj v w ↔ (DK ℓ).Adj v.1 w.1 := fun v w => Iff.rfl
  have hbip : ∀ v w : Vfib ℓ, (fibreGraph ℓ).Adj v w → (v.1.1 = PL.P ↔ w.1.1 = PL.L) := by
    intro v w h
    rw [hadj] at h
    simp only [DK, coordGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · simp [h1, h2]
    · rw [h1, h2]; simp
  have hcol : ∀ v w : Vtx (4 * ℓ - 3) (Fin 256), colour cK v w = colour cK w v := by
    intro v w; simp [colour, add_comm]
  have hinj : Function.Injective f := by
    intro v v' hvv'
    have h1 := hf v
    have h2' := hf v'
    rw [hvv'] at h1
    -- both v and v' are neighbours of w = f v'
    have htag : v.1.1 = v'.1.1 := by
      have a1 := hbip v (f v') h1.1
      have a2 := hbip v' (f v') h2'.1
      cases hv : v.1.1 <;> cases hv' : v'.1.1 <;> simp_all
    have hcc : cc v = cc v' := by simp only [cc, htag]
    refine (h2 (f v') (cc v)).unique ⟨h1.1.symm, by rw [hcol]; exact h1.2⟩
      ⟨h2'.1.symm, by rw [hcol, hcc]; exact h2'.2⟩
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  set e := Equiv.ofBijective f hbij with he
  refine ⟨e.symm, ?_⟩
  ext w v
  rw [permMatrix_apply']
  have hiff : (e.symm w = v) ↔ ((DK ℓ).Adj v.1 w.1 ∧ colour cK v.1 w.1 = cK (cc v)) := by
    rw [Equiv.symm_apply_eq]
    constructor
    · rintro rfl
      exact hf v
    · intro h
      exact huniq v w h
  simp only [rawPerm, pairPerm]
  by_cases hc : e.symm w = v
  · rw [if_pos hc]; exact if_pos (hiff.mp hc)
  · rw [if_neg hc]; exact if_neg (fun h => hc (hiff.mpr h))

lemma encU_isPerm (m : ℕ)
    (h2 : ∀ v : Vfib (3 * m), ∀ c : Fin 256, ∃! w : Vfib (3 * m),
      (fibreGraph (3 * m)).Adj v w ∧ colour cK v.1 w.1 = cK c) (j : Fin 2048) :
    IsPermMat (encU m j) := by
  unfold encU
  exact ((rawPerm_isPerm _ h2 _).mul (rawPerm_isPerm _ h2 _)).mul (rawPerm_isPerm _ h2 _).inv

lemma vnU_isPerm (m : ℕ)
    (h2 : ∀ v : Vfib m, ∀ c : Fin 256, ∃! w : Vfib m,
      (fibreGraph m).Adj v w ∧ colour cK v.1 w.1 = cK c) (j : Fin 64) :
    IsPermMat (vnU m j) := rawPerm_isPerm _ h2 _

end fibre

section real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- a real matrix whose complexification is positive semidefinite is positive semidefinite -/
lemma psd_of_toC {M : Matrix n n ℝ} (h : (toC M).PosSemidef) : M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at h ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simp only [toC, conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal] at this
    simpa using (Complex.ofReal_injective this)
  · have h2 := h.2 (fun i => (x i : ℂ))
    have e : star (fun i => (x i : ℂ)) ⬝ᵥ (toC M *ᵥ fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, toC, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, star_trivial]
      push_cast; rfl
    rw [e] at h2
    exact Complex.zero_le_real.mp h2

lemma toC_eq_of_im {M : Matrix n n ℂ} (h : ∀ i j, (M i j).im = 0) : toC (M.map Complex.re) = M := by
  ext i j
  apply Complex.ext <;> simp [toC, h i j]

lemma toC_one_sub_mul (F : Matrix n n ℝ) : toC (1 - F * F) = 1 - toC F * toC F := by
  have h : toC (1 - F * F) = (1 - F * F).map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  have h2 : toC F = F.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  rw [h, h2, Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma ntr_toC (M : Matrix n n ℝ) : ntr (toC M) = ((ntr M : ℝ) : ℂ) := by
  simp [ntr, toC, Matrix.trace, Matrix.map_apply]

end real

end G21
end sec_Glue

open Matrix
open scoped ComplexOrder
open RenyiGapFreeGirth

namespace G22

/-- the numerical margin of Corollary 2.2 -/
lemma numeric_margin :
    (1 : ℝ) / 1024 <
      ((2 : ℝ) - 1) / 2 * Real.log 2 + Real.log 256 / 256
        - 2 * Real.log (1 + Real.sqrt (103 / 2) ^ 2 / 256)
        - 2 * (256 ^ 2 * ((2 : ℝ) ^ 40)⁻¹) * Real.log 256
        - hb (256 ^ 2 * ((2 : ℝ) ^ 40)⁻¹) := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  have hC : Real.sqrt (103 / 2) ^ 2 = 103 / 2 := Real.sq_sqrt (by norm_num)
  have hε : (256 : ℝ) ^ 2 * ((2 : ℝ) ^ 40)⁻¹ = ((2 : ℝ) ^ 24)⁻¹ := by norm_num
  rw [hC, hε, h256]
  -- log (615/512) ≤ 0.1835
  have hL : Real.log (1 + 103 / 2 / 256) ≤ 0.1835 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := (0.1835 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this ⊢
    linarith
  -- the binary entropy term
  set ε : ℝ := ((2 : ℝ) ^ 24)⁻¹ with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hεdef]; norm_num
  have hb_le : hb ε ≤ ε * (24 * Real.log 2 + 1) := by
    unfold hb Real.binEntropy
    have h1 : Real.log ε⁻¹ = 24 * Real.log 2 := by
      rw [hεdef, inv_inv, Real.log_pow]; norm_num
    have h2 : Real.log (1 - ε)⁻¹ ≤ (1 - ε)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
    have h3 : (1 - ε) * ((1 - ε)⁻¹ - 1) = ε := by
      field_simp; ring
    have h4 : (1 - ε) * Real.log (1 - ε)⁻¹ ≤ ε := by
      calc (1 - ε) * Real.log (1 - ε)⁻¹ ≤ (1 - ε) * ((1 - ε)⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = ε := h3
    rw [h1]
    linarith
  have hεv : ε = 1 / 16777216 := by rw [hεdef]; norm_num
  rw [hεv] at hb_le ⊢
  nlinarith

end G22

open G21 in
/-- **Corollary 2.2**, reduced to Propositions 5.1, 5.4, 6.5 and Proposition 4.8. -/
theorem solution :
    IsChannel PhiStar ∧ HasRealAlgEntries PhiStar ∧
    (∀ s, ∃ σ : Equiv.Perm (InVN mstar), WVN mstar s = σ.permMatrix ℝ) ∧
    (∀ i j, IsRealAlg (Fstar i j)) ∧
    (Fstar.map Complex.re)ᵀ = Fstar.map Complex.re ∧
    (Fstar.map Complex.re).PosSemidef ∧ (1 - Fstar.map Complex.re).PosSemidef ∧
    Fintype.card (InVN mstar) = 2 ^ 37608898 ∧ Fintype.card (Br 64 2 1) = 256 ∧
    (1 : ℝ) / 1024 < gap PhiStar ((1 : ℝ) : WithTop ℝ) := by
  have hms : 2 ≤ mstar := by unfold mstar dstar; norm_num
  have h51 := proposition_5_1 mstar hms
  have h2 : ∀ v : Vfib mstar, ∀ c : Fin 256, ∃! w : Vfib mstar,
      (fibreGraph mstar).Adj v w ∧ colour cK v.1 w.1 = cK c := fun v => (h51.2.1 v).2
  have hcardV : Fintype.card (Vfib mstar) = 2 ^ (24 * mstar - 7) := h51.2.2.2.2.2.2
  have hU : ∀ j, IsPermMat (vnU mstar j) := vnU_isPerm mstar h2
  have h54 := (proposition_5_4 mstar hms).2.2.1
  have h65 := proposition_6_5
  set F : Matrix (InVN mstar) (InVN mstar) ℝ := Fstar.map Complex.re with hFdef
  have hFim : ∀ i j, (Fstar i j).im = 0 := fun i j => (h65.1 i j).1
  have hFC : toC F = Fstar := toC_eq_of_im hFim
  have hFs : Fᵀ = F := by
    rw [hFdef, ← Matrix.transpose_map, h65.2.1]
  have hF0 : F.PosSemidef := psd_of_toC (by rw [hFC]; exact h65.2.2.1.posSemidef)
  have hF1 : (1 - F).PosSemidef := by
    apply psd_of_toC
    have : toC (1 - F) = 1 - toC F := by
      have h : toC (1 - F) = (1 - F).map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
      have h' : toC F = F.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
      rw [h, h', Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_one _ (map_zero _) (map_one _)]
    rw [this, hFC]
    exact h65.2.2.2.1
  let π : G 64 2 1 →* Matrix.orthogonalGroup (InVN mstar) ℝ := piHom (γ := 2) (r := 1) (vnU mstar) hU
  have hbr : brOf π = WVN mstar := rfl
  have h62 : FourLetter (fun x => (π x : Matrix (InVN mstar) (InVN mstar) ℝ)) := h54
  have hcomp : CompressT (brOf π) F Cstar := by
    intro A hA
    rw [hbr, hFC]
    exact h65.2.2.2.2.1 A hA
  have hK : (Kof 64 2 : ℝ) = 256 := by unfold Kof; norm_num
  have h88b : ((Kof 64 2 : ℝ) + 1) * ntr (1 - F * F) ≤ deltaStar := by
    have h := h65.2.2.2.2.2.1
    rw [← hFC, ← toC_one_sub_mul, ntr_toC, Complex.ofReal_re] at h
    rw [hK]
    have : ((Dstar : ℕ) : ℝ) = 256 := by unfold Dstar; norm_num
    rw [this] at h
    exact h.le
  have hδ0 : 0 < deltaStar := by unfold deltaStar; positivity
  have hδK : deltaStar < 1 / (Kof 64 2 : ℝ) ^ 2 := by rw [hK]; unfold deltaStar; norm_num
  have hC0 : 0 ≤ Cstar := Real.sqrt_nonneg _
  have h48 := proposition_4_8 64 2 (by norm_num) (by norm_num) π h62 F hFs hF0 hF1 Cstar deltaStar
    hC0 hδ0 hδK hcomp h88b
  refine ⟨h65.2.2.2.2.2.2.1, h65.2.2.2.2.2.2.2, fun s => legRep_isPerm (vnU mstar) hU (gs s),
    h65.1, hFs, hF0, hF1, ?_, ?_, ?_⟩
  · show Fintype.card (Leg 2 1 → Vfib mstar) = 2 ^ 37608898
    rw [Fintype.card_fun, hcardV, ← pow_mul]
    congr 1
  · simp [Br, Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  · have hgap : PhiStar = chanForm (brOf π) F := rfl
    rw [hgap]
    refine lt_of_lt_of_le ?_ h48
    simp only [hK]
    have := G22.numeric_margin
    simp only [Cstar, deltaStar] at this ⊢
    push_cast at this ⊢
    exact this
