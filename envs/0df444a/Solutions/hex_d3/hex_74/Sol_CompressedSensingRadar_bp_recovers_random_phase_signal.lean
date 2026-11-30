-- Prove2me | solution 1 for CompressedSensingRadar.bp_recovers_random_phase_signal
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:04:33.162214+00:00
-- url     : https://prove2.me/submissions/094054cc-e655-4129-bc08-fcdbf56ae724

import Mathlib
import Definitions.hex_ee.hex_c9.Def_CompressedSensingRadar_Basic

open MeasureTheory ProbabilityTheory

namespace CompressedSensingRadar

theorem _root_.solution (N : ℕ) (Φ : Matrix (Fin N) (Fin (N ^ 2)) ℂ)
    (hΦ : HasUnitAtoms Φ) (T : Finset (Fin (N ^ 2))) (ζ : ℝ) (hζ : 0 < ζ)
    (hK : 8 * coherence Φ ^ 2 * T.card ≤ 1 / Real.log ((N : ℝ) ^ 2 / ζ))
    (hσ : LeastSingValGe (subdict Φ T) (1 / Real.sqrt 2)) :
    1 - 2 * ζ ≤ bpProbOnSupport Φ T := by
  by_cases hz : 1 ≤ 2 * ζ
  · exact (sub_nonpos.mpr hz).trans ENNReal.toReal_nonneg
  by_cases ht : 2 * (T.card : ℝ) * coherence Φ < 1 + coherence Φ
  · rw [onSupport Φ hΦ T ht]; linarith
  classical
  let A := subdict Φ T
  let G := subGram Φ T
  have normid {k : Type} [Fintype k] (x : k → ℂ) : norm2 x = ‖WithLp.toLp 2 x‖ := by
    rw [EuclideanSpace.norm_eq]; rfl
  have gram_bound (v : T → ℂ) : norm2 v ≤ 2 * norm2 (G.mulVec v) := by
    let x := WithLp.toLp 2 v
    let y := A.toEuclideanLin x
    have ev : G.toEuclideanLin x = A.conjTranspose.toEuclideanLin y := by
      change WithLp.toLp 2 ((A.conjTranspose * A).mulVec v) = _
      rw [← Matrix.mulVec_mulVec]; rfl
    have e := re_inner_le_norm (𝕜 := ℂ) x (G.toEuclideanLin x)
    rw [ev, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq] at e
    have lower := hσ v
    rw [normid, normid] at lower
    change 1 / Real.sqrt 2 * ‖x‖ ≤ ‖y‖ at lower
    have hs : ‖x‖ ≤ Real.sqrt 2 * ‖y‖ := by
      field_simp at lower
      linarith only [lower]
    have square := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hs
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at square
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← ev] at e
    change ‖y‖^2 ≤ ‖x‖ * ‖G.toEuclideanLin x‖ at e
    rw [normid,normid]
    change ‖x‖ ≤ 2 * ‖G.toEuclideanLin x‖
    by_cases hx : ‖x‖ = 0
    · rw [hx]; positivity
    · exact le_of_mul_le_mul_left (by nlinarith only [square,e] :
        ‖x‖ * ‖x‖ ≤ ‖x‖ * (2 * ‖G.toEuclideanLin x‖)) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
  have solveGram (b : T → ℂ) : ∃ v, G.mulVec v = b ∧ norm2 v ≤ 2 * norm2 b := by
    have inj : Function.Injective G.mulVec := by
      intro x y he
      have z := gram_bound (x-y)
      rw [Matrix.mulVec_sub, he, sub_self, normid, normid, WithLp.toLp_zero, norm_zero, mul_zero] at z
      exact sub_eq_zero.mp ((WithLp.toLp_eq_zero (p:=2)).mp (norm_le_zero_iff.mp z))
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp inj) b
    exact ⟨v,hv,hv ▸ gram_bound v⟩
  have hb3 : ∀ i i' : Fin (N^2), BddAbove (Set.range fun (_ : i ≠ i') => ‖ip (atom Φ i) (atom Φ i')‖) :=
    fun i i' => ⟨‖ip (atom Φ i) (atom Φ i')‖, by rintro _ ⟨_, rfl⟩; rfl⟩
  have hb2 : ∀ i : Fin (N^2), BddAbove (Set.range fun i' => ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
    fun _ => (Set.finite_range _).bddAbove
  have hb1 : BddAbove (Set.range fun i : Fin (N^2) => ⨆ i', ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
    (Set.finite_range _).bddAbove
  have hμ_le : ∀ i i' : Fin (N^2), i ≠ i' → ‖ip (atom Φ i) (atom Φ i')‖ ≤ coherence Φ := by
    intro i i' hne
    unfold coherence
    refine le_ciSup_of_le hb1 i ?_
    refine le_ciSup_of_le (hb2 i) i' ?_
    exact le_ciSup (hb3 i i') hne
  have offCoeffs (j : Fin (N^2)) (hj : j ∉ T) :
      ∃ a, G.mulVec a = A.conjTranspose.mulVec (atom Φ j) ∧
        norm2 a ^ 2 ≤ 4 * coherence Φ ^ 2 * T.card := by
    let b := A.conjTranspose.mulVec (atom Φ j)
    obtain ⟨a,he,hn⟩ := solveGram b
    refine ⟨a,he,?_⟩
    have bound (i : T) : ‖b i‖ ≤ coherence Φ := hμ_le i j (fun eq => hj (eq ▸ i.property))
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      (sq_le_sq₀ (norm_nonneg (b i)) ((norm_nonneg _).trans (bound i))).mpr (bound i))
    have hb : norm2 b ^ 2 ≤ T.card * coherence Φ ^ 2 := by
      rw [norm2,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simpa using sum
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mpr hn
    change norm2 a ^ 2 ≤ (2 * norm2 b)^2 at hs
    nlinarith only [hs,hb]
  let cert (w : Fin (N^2) × Fin 2 → ℝ) := ∃ v : Fin N → ℂ,
    (∀ i, ‖ip v (atom Φ i)‖ ≤ 1) ∧
    (∀ i ∈ T, (ip v (atom Φ i) * maskedSignal T w i).re = ‖maskedSignal T w i‖) ∧
    (∀ i ∉ T, ‖ip v (atom Φ i)‖ < 1)
  have coeff (j : Fin (N^2)) : ∃ a, G.mulVec a = A.conjTranspose.mulVec (atom Φ j) ∧
      (j ∉ T → norm2 a ^ 2 ≤ 4 * coherence Φ ^ 2 * T.card) := by
    by_cases hj : j ∈ T
    · obtain ⟨a,h,_⟩ := solveGram (A.conjTranspose.mulVec (atom Φ j))
      exact ⟨a,h,fun hn => (hn hj).elim⟩
    · obtain ⟨a,h,hb⟩ := offCoeffs j hj
      exact ⟨a,h,fun _ => hb⟩
  choose a ha hvar using coeff
  let phase (w : Fin (N^2) × Fin 2 → ℝ) (i : T) :=
    maskedSignal T w i / (‖maskedSignal T w i‖ : ℂ)
  have ipstar {k : Type} [Fintype k] (x y : k → ℂ) : star (ip x y) = ip y x := by
    simp [ip,map_sum,mul_comm]
  have adj {k m : Type} [Fintype k] [Fintype m] (B : Matrix m k ℂ) (x : k → ℂ) (y : m → ℂ) :
      ip (B.mulVec x) y = ip x (B.conjTranspose.mulVec y) := by
    change dotProduct (star (B.mulVec x)) y = dotProduct (star x) (B.conjTranspose.mulVec y)
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec]
  have selfadj (x y : T → ℂ) : ip x (G.mulVec y) = ip (G.mulVec x) y := by
    change ip x ((A.conjTranspose*A).mulVec y) = ip ((A.conjTranspose*A).mulVec x) y
    rw [adj,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have build (w) (ok : ∀ j ∉ T, ‖ip (phase w) (a j)‖ < 1) : cert w := by
    obtain ⟨x,hx,_⟩ := solveGram (phase w)
    let v := A.mulVec x
    have cross (j) : ip v (atom Φ j) = ip (phase w) (a j) := by
      rw [show v = A.mulVec x from rfl,adj, ← ha j,selfadj,hx]
    have diag (i : T) : ip v (atom Φ i) = star (phase w i) := by
      have e := congrFun hx i
      rw [show G = A.conjTranspose*A from rfl, ← Matrix.mulVec_mulVec] at e
      change ip (atom Φ i) v = phase w i at e
      rw [← e,ipstar]
    have unit (z : ℂ) : ‖z / (‖z‖ : ℂ)‖ ≤ 1 := by
      by_cases ez : z = 0
      · simp [ez]
      · simp [norm_div, norm_ne_zero_iff.mpr ez]
    have sat (z : ℂ) : (star (z / (‖z‖ : ℂ)) * z).re = ‖z‖ := by
      by_cases ez : z = 0
      · simp [ez]
      · have en : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ez)
        have ec : star (z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
          rw [star_div₀, show star (‖z‖ : ℂ) = (‖z‖ : ℂ) by simp, div_mul_eq_mul_div,
            div_eq_iff en, mul_comm (star z), ← starRingEnd_apply, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
        rw [ec,Complex.ofReal_re]
    refine ⟨v,?_,?_,fun j hj => (cross j) ▸ ok j hj⟩
    · intro j
      by_cases hj : j ∈ T
      · rw [diag ⟨j,hj⟩,norm_star]
        exact unit _
      · exact ((cross j) ▸ ok j hj).le
    · intro j hj
      rw [diag ⟨j,hj⟩]
      exact sat _
  have inc : {w | cert w} ⊆ {w | BPRecovers Φ (Φ.mulVec (maskedSignal T w)) (maskedSignal T w)} := by
    rintro w ⟨v,hu,hs,ho⟩
    exact certificate Φ T _ (fun i hi => by simp [maskedSignal,hi]) hσ v hu hs ho
  refine le_trans ?_ (measureReal_mono (μ := gaussCoeffs _) inc (by unfold gaussCoeffs; finiteness))
  let μ := gaussCoeffs (N^2)
  letI : IsProbabilityMeasure μ := by dsimp [μ,gaussCoeffs]; infer_instance
  let d := (N:ℝ)^2
  have hN : N ≠ 0 := by
    rintro rfl
    have e : T.card = 0 := by have := T.card_le_univ; simpa using this
    have nonneg : 0 ≤ coherence Φ := by
      unfold coherence
      exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
    apply ht
    rw [e]; push_cast; linarith
  have hd : 1 ≤ d := by
    have h : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    dsimp [d]; nlinarith
  let L := Real.log (d / ζ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hζ).mpr (by linarith))
  let t := 2*L
  have htpos : 0 < t := by dsimp [t]; positivity
  let flip (i : T) (w : Fin (N^2) × Fin 2 → ℝ) (p : Fin (N^2) × Fin 2) :=
    if p.1 = i.val then -w p else w p
  have mp (i : T) : MeasurePreserving (flip i) μ μ := by
    apply measurePreserving_pi (fun _ : Fin (N^2) × Fin 2 => gaussianReal 0 2⁻¹)
      (fun _ : Fin (N^2) × Fin 2 => gaussianReal 0 2⁻¹)
      (f := fun (p : Fin (N^2) × Fin 2) (r : ℝ) => if p.1 = i.val then -r else r)
    intro p
    by_cases h : p.1 = i.val
    · simp only [h,if_true]
      exact ⟨measurable_neg,by simp [gaussianReal_map_neg]⟩
    · simp only [h,if_false]
      exact MeasurePreserving.id _
  have phm (i : T) : Measurable (fun w => phase w i) := by
    dsimp [phase,maskedSignal]
    simp only [i.property,if_true]
    fun_prop
  have phnorm (i : T) (w) : ‖phase w i‖ ≤ 1 := by
    by_cases h : maskedSignal T w i = 0
    · simp [phase,h]
    · simp [phase,norm_div,norm_ne_zero_iff.mpr h]
  let bad (j : Fin (N^2)) := {w | j ∉ T ∧ 1 ≤ ‖ip (phase w) (a j)‖}
  have mb (j) : MeasurableSet (bad j) := by
    apply MeasurableSet.inter (MeasurableSet.const _)
    have hm : Measurable (fun w => ip (phase w) (a j)) := Finset.measurable_fun_sum Finset.univ
      fun i _ => (Complex.continuous_conj.measurable.comp (phm i)).mul measurable_const
    exact measurableSet_le (measurable_const (a := (1:ℝ))) hm.norm
  have tail (j) : μ.real (bad j) ≤ 2 * (ζ/d) := by
    by_cases hj : j ∈ T
    · simp [bad,hj]; positivity
    let X (i : T) (w) := (t:ℂ) * (star (phase w i) * a j i)
    let c (i : T) := t * ‖a j i‖
    have xm (i) : Measurable (X i) := measurable_const.mul ((Complex.continuous_conj.measurable.comp (phm i)).mul measurable_const)
    have xb (i w) : ‖X i w‖ ≤ c i := by
      simp only [X,c,norm_mul,norm_star,Complex.norm_real, Real.norm_of_nonneg htpos.le]
      have u := phnorm i w
      calc
        _ ≤ t * (1 * ‖a j i‖) := by gcongr
        _ = _ := by ring
    have xf (i k : T) (w) : X k (flip i w) = if i=k then -X k w else X k w := by
      by_cases e : i=k
      · subst k
        have q : maskedSignal T (flip i w) i = -maskedSignal T w i := by
          simp [maskedSignal,flip,i.property]; ring
        simp [X,phase,q,neg_div]
      · have en : k.val ≠ i.val := fun h => e (Subtype.ext h.symm)
        simp [X,phase,maskedSignal,flip,en,k.property,e]
    obtain ⟨integ,mgf⟩ := symmMGF μ X c xm xb flip mp xf Finset.univ
    have vb := hvar j hj
    have hv : (∑ i, ‖a j i‖^2) ≤ 1/(2*L) := by
      rw [norm2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at vb
      change 8 * _ * _ ≤ 1/L at hK
      rw [le_div_iff₀ hL] at hK
      apply (le_div_iff₀ htpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right vb hL.le,hK]
    have vs : (∑ i, (c i)^2/2) ≤ L := by
      simp only [c,mul_pow,div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      have m := mul_le_mul_of_nonneg_left hv (sq_nonneg t)
      have q : t^2 * (1/(2*L)) = 2*L := by dsimp [t]; field_simp <;> ring
      rw [q] at m
      linarith only [m]
    have mark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun w => Real.cosh ‖∑ i, X i w‖) (ae_of_all _ fun _ => (Real.cosh_pos _).le)
      integ (Real.exp t / 2)
    have sub : bad j ⊆ {w | Real.exp t / 2 ≤ Real.cosh ‖∑ i, X i w‖} := by
      intro w hw
      have hn := hw.2
      have he : (∑ i, X i w) = (t:ℂ) * ip (phase w) (a j) := (Finset.mul_sum ..).symm
      rw [Set.mem_setOf_eq,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg htpos.le]
      calc
        _ ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
        _ ≤ _ := Real.cosh_le_cosh.mpr (by rw [abs_of_pos htpos,abs_of_nonneg (mul_nonneg htpos.le (norm_nonneg _))]
                                            ; nlinarith only [mul_le_mul_of_nonneg_left hn htpos.le])
    have res := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) sub) (by positivity : 0 ≤ Real.exp t / 2)).trans
      (mark.trans (mgf.trans (Real.exp_le_exp.mpr vs)))
    have el : Real.exp L = d/ζ := Real.exp_log (by positivity)
    rw [show t=L+L by dsimp [t]; ring, Real.exp_add,el] at res
    have dp : 0 < d := by linarith
    calc
      μ.real (bad j) ≤ (d/ζ)/(d/ζ * (d/ζ)/2) :=
        (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (μ.real (bad j))] using res)
      _ = _ := by field_simp <;> ring
  have bound := (measureReal_iUnion_fintype_le (μ:=μ) bad).trans (Finset.sum_le_sum fun j _ => tail j)
  have hh : μ.real (⋃ j, bad j) ≤ 2*ζ := by
    calc
      _ ≤ ∑ _ : Fin (N^2), 2 * (ζ/d) := bound
      _ = 2*ζ := by simp [d] <;> field_simp <;> ring
  have incl : (⋃ j, bad j)ᶜ ⊆ {w | cert w} := by
    intro w hw
    apply build w
    intro j hj
    by_contra! hn
    exact hw (Set.mem_iUnion.mpr ⟨j,hj,hn⟩)
  have low := measureReal_mono (μ:=μ) incl
  rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion mb)] at low
  linarith only [low,hh]
where
  recover {n M : ℕ} (Φ : Matrix (Fin n) (Fin M) ℂ) (hΦ : HasUnitAtoms Φ)
      (K : ℕ) (hK : 2 * (K : ℝ) * coherence Φ < 1 + coherence Φ)
      (s : Fin M → ℂ) (hs : IsSparse K s) : BPRecovers Φ (Φ.mulVec s) s := by
    classical
    have hb3 : ∀ i i' : Fin M, BddAbove (Set.range fun (_ : i ≠ i') => ‖ip (atom Φ i) (atom Φ i')‖) :=
      fun i i' => ⟨‖ip (atom Φ i) (atom Φ i')‖, by rintro _ ⟨_, rfl⟩; rfl⟩
    have hb2 : ∀ i : Fin M, BddAbove (Set.range fun i' => ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
      fun _ => (Set.finite_range _).bddAbove
    have hb1 : BddAbove (Set.range fun i : Fin M => ⨆ i', ⨆ (_ : i ≠ i'), ‖ip (atom Φ i) (atom Φ i')‖) :=
      (Set.finite_range _).bddAbove
    have hμ_le : ∀ i i' : Fin M, i ≠ i' → ‖ip (atom Φ i) (atom Φ i')‖ ≤ coherence Φ := by
      intro i i' hne
      unfold coherence
      refine le_ciSup_of_le hb1 i ?_
      refine le_ciSup_of_le (hb2 i) i' ?_
      exact le_ciSup (hb3 i i') hne
    have hip_self : ∀ i : Fin M, ip (atom Φ i) (atom Φ i) = 1 := fun i => by
      have h1 : Real.sqrt (∑ n, ‖atom Φ i n‖ ^ 2) = 1 := hΦ i
      have h2 : ∑ n, ‖atom Φ i n‖ ^ 2 = 1 := by
        have hnonneg : 0 ≤ ∑ n, ‖atom Φ i n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [Real.sq_sqrt hnonneg]
      unfold ip
      have h3 : ∀ n, star (atom Φ i n) * atom Φ i n = ((‖atom Φ i n‖ ^ 2 : ℝ) : ℂ) := fun n => by
        rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      simp_rw [h3]
      rw [← Complex.ofReal_one, ← h2]
      push_cast
      rfl
    have gram_error (h : Fin M → ℂ) (i : Fin M) :
        ‖ip (atom Φ i) (Φ.mulVec h) - h i‖ ≤ coherence Φ * (norm1 h - ‖h i‖) := by
      have hip_mulVec : ∀ i : Fin M,
          ip (atom Φ i) (Φ.mulVec h) = ∑ j : Fin M, h j * ip (atom Φ i) (atom Φ j) := fun i => by
        unfold ip atom Matrix.mulVec dotProduct
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      have h_split : ip (atom Φ i) (Φ.mulVec h) =
          h i + ∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j) := by
        rw [hip_mulVec i, ← Finset.add_sum_erase Finset.univ
          (fun j => h j * ip (atom Φ i) (atom Φ j)) (Finset.mem_univ i), hip_self i, mul_one]
      have h_erase_bound : ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖ ≤
          coherence Φ * (norm1 h - ‖h i‖) := by
        have h_sum_erase : ‖h i‖ + ∑ j ∈ Finset.univ.erase i, ‖h j‖ = norm1 h :=
          Finset.add_sum_erase Finset.univ (fun j => ‖h j‖) (Finset.mem_univ i)
        calc ‖∑ j ∈ Finset.univ.erase i, h j * ip (atom Φ i) (atom Φ j)‖
          _ ≤ ∑ j ∈ Finset.univ.erase i, ‖h j * ip (atom Φ i) (atom Φ j)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, ‖h j‖ * coherence Φ := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (hμ_le i j (Ne.symm (Finset.ne_of_mem_erase hj))) (norm_nonneg _)
          _ = (∑ j ∈ Finset.univ.erase i, ‖h j‖) * coherence Φ := (Finset.sum_mul _ _ _).symm
          _ = coherence Φ * (norm1 h - ‖h i‖) := by rw [← h_sum_erase]; ring
      simpa only [h_split,add_sub_cancel_left] using h_erase_bound
    have null_bound (h : Fin M → ℂ) (hz : Φ.mulVec h = 0) (i : Fin M) :
        (1 + coherence Φ) * ‖h i‖ ≤ coherence Φ * norm1 h := by
      have e := gram_error h i
      simp only [hz, ip, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub,norm_neg] at e
      linarith only [e]
    let support (x : Fin M → ℂ) : Finset (Fin M) := {i | x i ≠ 0}.toFinset
    have card (x : Fin M → ℂ) : (support x).card = suppCard x :=
      (Set.ncard_eq_toFinset_card' _).symm
    have nonneg : 0 ≤ coherence Φ := by
      unfold coherence
      exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
    have positive (x : Fin M → ℂ) (hx : x ≠ s) : 0 < norm1 (s - x) := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ s i := by by_contra! h; exact hx (funext h)
      apply Finset.sum_pos' (fun _ _ => norm_nonneg _)
      exact ⟨i, Finset.mem_univ _, norm_pos_iff.mpr (sub_ne_zero.mpr hi.symm)⟩
    have mass (x : Fin M → ℂ) (he : Φ.mulVec x = Φ.mulVec s) (U : Finset (Fin M)) :
        (1 + coherence Φ) * ∑ i ∈ U, ‖(s-x) i‖ ≤ U.card * (coherence Φ * norm1 (s-x)) := by
      have hz : Φ.mulVec (s-x) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
      rw [Finset.mul_sum]
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
        (fun i (_ : i ∈ U) => null_bound (s-x) hz i)
    have strict (x : Fin M → ℂ) (he : Φ.mulVec x = Φ.mulVec s) (hx : x ≠ s) : norm1 s < norm1 x := by
      by_contra! hle
      let S := support s
      have cone : norm1 (s-x) ≤ 2 * ∑ i ∈ S, ‖(s-x) i‖ := by
        have a := Finset.sum_add_sum_compl S (fun i => ‖s i‖)
        have b := Finset.sum_add_sum_compl S (fun i => ‖x i‖)
        have d := Finset.sum_add_sum_compl S (fun i => ‖(s-x) i‖)
        have van (i) (hi : i ∈ Sᶜ) : s i = 0 := by simpa [S,support] using Finset.mem_compl.mp hi
        have az : ∑ i ∈ Sᶜ, ‖s i‖ = 0 := Finset.sum_eq_zero fun i hi => by simp [van i hi]
        have dz : ∑ i ∈ Sᶜ, ‖(s-x) i‖ = ∑ i ∈ Sᶜ, ‖x i‖ := Finset.sum_congr rfl fun i hi => by simp [Pi.sub_apply,van i hi]
        have tri : ∑ i ∈ S, ‖s i‖ ≤ ∑ i ∈ S, ‖x i‖ + ∑ i ∈ S, ‖(s-x) i‖ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => by simpa [Pi.sub_apply] using norm_add_le (x i) (s i-x i)
        unfold norm1 at *
        linarith only [a,b,d,az,dz,tri,hle]
      have hpos := positive x hx
      have hc : (S.card : ℝ) ≤ K := by exact_mod_cast (show S.card ≤ K by rw [show S = support s from rfl, card]; exact hs)
      have m := mass x he S
      have u := mul_le_mul_of_nonneg_left cone (by linarith : 0 ≤ 1+coherence Φ)
      have v := mul_le_mul_of_nonneg_right hc (mul_nonneg nonneg hpos.le)
      linarith only [m,u,v,mul_lt_mul_of_pos_right hK hpos]
    intro x
    constructor
    · intro h
      by_contra hx
      exact (not_lt_of_ge (h.2 s rfl)) (strict x h.1 hx)
    · rintro rfl
      refine ⟨rfl, fun y hy => ?_⟩
      by_cases e : y = x
      · simp [e]
      · exact (strict y hy e).le
  onSupport {N M : ℕ} (Φ : Matrix (Fin N) (Fin M) ℂ) (hu : HasUnitAtoms Φ)
      (T : Finset (Fin M)) (ht : 2 * (T.card : ℝ) * coherence Φ < 1 + coherence Φ) : bpProbOnSupport Φ T = 1 := by
    classical
    have ev (w) : BPRecovers Φ (Φ.mulVec (maskedSignal T w)) (maskedSignal T w) := by
      apply recover Φ hu T.card ht
      unfold IsSparse suppCard
      rw [Set.ncard_eq_toFinset_card']
      apply Finset.card_le_card
      intro i hi
      by_contra h
      simpa [maskedSignal,h] using hi
    unfold bpProbOnSupport
    have allw : {w | BPRecovers Φ (Φ.mulVec (maskedSignal T w)) (maskedSignal T w)} = Set.univ := Set.eq_univ_of_forall ev
    rw [allw]
    unfold gaussCoeffs
    exact probReal_univ
  certificate {n M : ℕ} (Φ : Matrix (Fin n) (Fin M) ℂ) (T : Finset (Fin M)) (s : Fin M → ℂ)
      (hz : ∀ i ∉ T, s i = 0) (hsing : LeastSingValGe (subdict Φ T) (1 / Real.sqrt 2))
      (v : Fin n → ℂ) (hu : ∀ i, ‖ip v (atom Φ i)‖ ≤ 1)
      (hsat : ∀ i ∈ T, ((ip v (atom Φ i)) * s i).re = ‖s i‖)
      (hoff : ∀ i ∉ T, ‖ip v (atom Φ i)‖ < 1) : BPRecovers Φ (Φ.mulVec s) s := by
    classical
    let u i := ip v (atom Φ i)
    have evaluate (x : Fin M → ℂ) : (ip v (Φ.mulVec x)).re = ∑ i, (u i * x i).re := by
      have eqn : ip v (Φ.mulVec x) = ∑ i, u i * x i := by
        unfold ip Matrix.mulVec dotProduct
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp only [u, ip, atom, Finset.sum_mul, mul_assoc]
      rw [eqn,Complex.re_sum]
    have le (x : Fin M → ℂ) (i) : (u i * x i).re ≤ ‖x i‖ := calc
      _ ≤ ‖u i * x i‖ := Complex.re_le_norm _
      _ ≤ _ := by rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right (hu i) (norm_nonneg (x i))
    have sat (i) : (u i * s i).re = ‖s i‖ := by
      by_cases h : i ∈ T
      · exact hsat i h
      · simp [hz i h]
    have obj (x : Fin M → ℂ) (hx : Φ.mulVec x = Φ.mulVec s) :
        ∑ i, (u i * x i).re = norm1 s := by
      rw [← evaluate, hx, evaluate]
      simp [sat,norm1]
    have minimal (x : Fin M → ℂ) (hx : Φ.mulVec x = Φ.mulVec s) : norm1 s ≤ norm1 x := by
      rw [← obj x hx]
      exact Finset.sum_le_sum fun i _ => le x i
    intro x
    constructor
    · rintro ⟨feas,minx⟩
      have off (j) (hj : j ∉ T) : x j = 0 := by
        by_contra hn
        have hstr : (u j * x j).re < ‖x j‖ :=
          (Complex.re_le_norm _).trans_lt (by rw [norm_mul]; simpa using mul_lt_mul_of_pos_right (hoff j hj) (norm_pos_iff.mpr hn))
        have he := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => le x i) ⟨j,Finset.mem_univ _,hstr⟩
        rw [obj x feas] at he
        exact he.not_ge (minx s rfl)
      let d := x - s
      have zero (j) (hj : j ∉ T) : d j = 0 := by simp [d,off j hj,hz j hj]
      have null : Φ.mulVec d = 0 := by simp only [d, Matrix.mulVec_sub,feas,sub_self]
      have eqvec : (subdict Φ T).mulVec (fun j => d j.val) = Φ.mulVec d := by
        ext p
        change (∑ j : T, Φ p j.val * d j.val) = ∑ j, Φ p j * d j
        rw [Finset.univ_eq_attach, Finset.sum_attach T (fun j => Φ p j * d j)]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [zero j hj]
      have lower := hsing fun j => d j.val
      rw [eqvec,null] at lower
      have normid {ι : Type} [Fintype ι] (z : ι → ℂ) : norm2 z = ‖WithLp.toLp 2 z‖ := by
        rw [EuclideanSpace.norm_eq]; rfl
      simp only [normid, WithLp.toLp_zero, norm_zero] at lower
      have pos : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
      have heq : (fun j : T => d j.val) = 0 := by
        apply (WithLp.toLp_eq_zero (p:=2)).mp
        apply norm_le_zero_iff.mp
        exact nonpos_of_mul_nonpos_right lower pos
      funext j
      apply sub_eq_zero.mp
      by_cases hj : j ∈ T
      · exact congrFun heq ⟨j,hj⟩
      · exact zero j hj
    · rintro rfl
      exact ⟨rfl,minimal⟩
  radial (z w : ℂ) : Real.cosh ‖z+w‖ + Real.cosh ‖z-w‖ ≤
      2 * Real.cosh ‖z‖ * Real.cosh ‖w‖ := by
    have moment (n : ℕ) : ‖z+w‖^(2*n) + ‖z-w‖^(2*n) ≤
        (‖z‖+‖w‖)^(2*n) + (‖z‖-‖w‖)^(2*n) := by
      let l := (‖z‖-‖w‖)^2
      let h := (‖z‖+‖w‖)^2
      let a := ‖z+w‖^2
      let b := ‖z-w‖^2
      have total : a+b = h+l := by
        dsimp [a,b,h,l]
        linarith only [parallelogram_law_with_norm ℝ z w]
      have ha : a ≤ h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)
      have hb : b ≤ h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le _ _)
      have hl : 0 ≤ l := sq_nonneg _
      have hh : 0 ≤ h := sq_nonneg _
      simp only [pow_mul]
      change a^n + b^n ≤ h^n + l^n
      by_cases eq : h = l
      · have ea : a = h := by linarith
        have eb : b = l := by linarith
        simp [ea,eb]
      have pos : 0 < h-l := sub_pos.mpr (lt_of_le_of_ne (by linarith only [ha,hb,total]) (Ne.symm eq))
      let t := (h-a)/(h-l)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) pos.le
      have ht' : t ≤ 1 := (div_le_one pos).mpr (by linarith)
      have et : t * (h-l) = h-a := div_mul_cancel₀ _ pos.ne'
      have ca := (convexOn_pow (𝕜:=ℝ) n).2 hl hh ht (sub_nonneg.mpr ht') (show t+(1-t)=1 by ring)
      have cb := (convexOn_pow (𝕜:=ℝ) n).2 hl hh (sub_nonneg.mpr ht') ht (show 1-t+t=1 by ring)
      simp only [smul_eq_mul] at ca cb
      rw [show t*l+(1-t)*h=a by linarith only [et]] at ca
      rw [show (1-t)*l+t*h=b by linarith only [et,total]] at cb
      linarith only [ca,cb]
    have H := hasSum_le (g := fun n : ℕ => (‖z‖+‖w‖)^(2*n) / (2*n).factorial + (‖z‖-‖w‖)^(2*n) / (2*n).factorial) (f := fun n : ℕ => ‖z+w‖^(2*n) / (2*n).factorial + ‖z-w‖^(2*n) / (2*n).factorial)
      (fun n => by rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (moment n) (by positivity))
      ((Real.hasSum_cosh ‖z+w‖).add (Real.hasSum_cosh ‖z-w‖))
      ((Real.hasSum_cosh (‖z‖+‖w‖)).add (Real.hasSum_cosh (‖z‖-‖w‖)))
    rw [Real.cosh_add,Real.cosh_sub] at H
    linarith only [H]
  symmMGF {Ω k : Type} [MeasurableSpace Ω] [DecidableEq k] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : k → Ω → ℂ) (c : k → ℝ)
      (hm : ∀ i, Measurable (X i)) (hb : ∀ i w, ‖X i w‖ ≤ c i)
      (flip : k → Ω → Ω) (hp : ∀ i, MeasurePreserving (flip i) μ μ)
      (hf : ∀ i j w, X j (flip i w) = if i = j then -X j w else X j w)
      (S : Finset k) :
      Integrable (fun w => Real.cosh ‖∑ j ∈ S, X j w‖) μ ∧
      ∫ w, Real.cosh ‖∑ j ∈ S, X j w‖ ∂μ ≤ Real.exp (∑ j ∈ S, (c j)^2/2) := by
    classical
    let F (U : Finset k) (w : Ω) := Real.cosh ‖∑ j ∈ U, X j w‖
    have meas (U) : Measurable (F U) :=
      Real.continuous_cosh.measurable.comp (Finset.measurable_fun_sum U (fun i _ => hm i)).norm
    have intF (U) : Integrable (F U) μ := by
      apply Integrable.of_bound (meas U).aestronglyMeasurable (Real.cosh (∑ i ∈ U, c i))
      apply ae_of_all
      intro w
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (norm_nonneg _)]
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i w)).trans (le_abs_self _)
    refine ⟨intF S,?_⟩
    change ∫ w, F S w ∂μ ≤ _
    induction S using Finset.induction_on with
    | empty => simp [F]
    | @insert i U hi ih =>
      let V := insert i U
      have eqI : ∫ w, F V (flip i w) ∂μ = ∫ w, F V w ∂μ := by
        rw [← integral_map (hp i).measurable.aemeasurable]
        · rw [(hp i).map_eq]
        · exact (meas V).aestronglyMeasurable
      have intflip : Integrable (fun w => F V (flip i w)) μ :=
        (hp i).integrable_comp_of_integrable (intF V)
      have pair (w) : F V w + F V (flip i w) ≤ (2 * Real.cosh (c i)) * F U w := by
        let z := ∑ j ∈ U, X j w
        have same : ∑ j ∈ U, X j (flip i w) = z := Finset.sum_congr rfl fun j hj =>
          by rw [hf,if_neg (fun (e : i = j) => hi (e.symm ▸ hj))]
        simp only [F,V,Finset.sum_insert hi,same,hf i i,if_pos rfl]
        change Real.cosh ‖X i w + z‖ + Real.cosh ‖-X i w + z‖ ≤ _
        rw [add_comm (X i w), add_comm (-X i w), ← sub_eq_add_neg]
        have b : Real.cosh ‖X i w‖ ≤ Real.cosh (c i) := Real.cosh_le_cosh.mpr
          (by simpa only [abs_of_nonneg (norm_nonneg _)] using (hb i w).trans (le_abs_self _))
        exact (radial z (X i w)).trans (by nlinarith only [mul_le_mul_of_nonneg_left b (Real.cosh_pos ‖z‖).le])
      have q := integral_mono ((intF V).add intflip) ((intF U).const_mul (2 * Real.cosh (c i))) pair
      simp only [Pi.add_apply] at q
      rw [integral_add (intF V) intflip,eqI,integral_const_mul] at q
      rw [Finset.sum_insert hi,Real.exp_add]
      exact (show ∫ w, F V w ∂μ ≤ Real.cosh (c i) * ∫ w, F U w ∂μ by linarith only [q]).trans
        (mul_le_mul (Real.cosh_le_exp_half_sq _) ih (integral_nonneg fun _ => (Real.cosh_pos _).le) (Real.exp_pos _).le)

end CompressedSensingRadar
