-- Prove2me | solution 1 for RationalPolytope.dyadic_ball_of_strict_separators
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:17:48.560936+00:00
-- url     : https://prove2.me/submissions/55daf736-c594-4d3d-acef-b42f786479a7

import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_28.hex_54.Def_HMBinPacking_Casts
import Theorems.hex_39.hex_a2.Thm_RationalPolytope_short_integer_separating_hyperplane
open HMBinPacking ExponomialAssortment.FPTAS Matrix Set Finset
open scoped Classical
noncomputable section
namespace PackingDualRadius

private lemma natlen (a : ℕ) : (encodeNat a).length=2*a.size+1 := by
  simp [encodeNat,Nat.size_eq_bits_len]; omega
private lemma ratlen (a : ℚ) : (encodeRat a).length=2*a.num.natAbs.size+2*a.den.size+3 := by
  simp [encodeRat,encodeInt,natlen]; omega
private lemma rint (a : ℤ) : (encodeRat (a:ℚ)).length=2*a.natAbs.size+5 := by
  simp [ratlen,Nat.size_one]
private lemma vecLen {n : ℕ} (v : Fin n→ℚ) : (encVec v).length=∑ i,(encodeRat (v i)).length := by
  simp [encVec,List.sum_ofFn,Function.comp_def]

private lemma clear {n v : ℕ} (p : Fin n → ℚ) (hv : (encVec p).length ≤ v) :
    ∃ (c : ℕ) (r : Fin n→ℤ), 0<c ∧ c≤2^(2*v) ∧ (∀ i, |r i| ≤ ((2^(2*v):ℕ):ℤ)) ∧
      ∀ i, (r i:ℝ) = (c:ℝ)*(p i:ℝ) := by
  let c := ∏ i,(p i).den
  let t := fun i : Fin n => ∏ j ∈ Finset.univ.erase i,(p j).den
  let r := fun i => (p i).num*(t i:ℤ)
  let d := ∑ j,(p j).den.size
  have dv : d ≤ v := by
    apply le_trans _ hv; rw [vecLen]; apply Finset.sum_le_sum; intro i _; rw [ratlen]; omega
  have nle (i : Fin n) : (p i).num.natAbs.size ≤ v := by
    rw [vecLen] at hv
    have h := Finset.single_le_sum (f:=fun j=>(encodeRat (p j)).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    rw [ratlen] at h; omega
  have cp : 0 < c := Finset.prod_pos (fun i _=>(p i).den_pos)
  have cb : c ≤ 2^d := by
    dsimp only [c,d]; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i _=>(Nat.lt_size_self _).le)
  have eqn (i) : (p i).den*t i=c := Finset.mul_prod_erase Finset.univ (fun j=>(p j).den) (Finset.mem_univ i)
  refine ⟨c,r,cp,cb.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_⟩
  · intro i
    have ht : t i ≤ c := by rw [← eqn i]; exact Nat.le_mul_of_pos_left _ (p i).den_pos
    have hn : (p i).num.natAbs ≤ 2^v := (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (nle i))
    have hp := Nat.mul_le_mul hn (ht.trans (cb.trans (Nat.pow_le_pow_right (by decide) dv)))
    rw [← pow_add,show v+v=2*v by omega] at hp
    have hri : (r i).natAbs ≤ 2^(2*v) := by simpa [r,Int.natAbs_mul] using hp
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hri)
  · intro i
    have hden : ((p i).den : ℚ) ≠ 0 := by exact_mod_cast (p i).den_ne_zero
    have ha := (div_eq_iff hden).mp (p i).num_div_den
    have hq : (r i : ℚ) = (c : ℚ)*p i := by
      rw [← eqn i,Nat.cast_mul]
      simp only [r,Int.cast_mul,Int.cast_natCast]
      linear_combination (t i:ℚ)*ha
    exact_mod_cast hq


private lemma magnitude {n v : ℕ} (q : Fin n→ℚ) (hh : (encVec q).length≤v) (i : Fin n) :
    |(q i:ℝ)| ≤ (2:ℝ)^v := by
  have hi := Finset.single_le_sum (f:=fun j=>(encodeRat (q j)).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  rw [vecLen] at hh; rw [ratlen] at hi
  have hn : (q i).num.natAbs ≤ 2^v := (Nat.lt_size_self _).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : (1:ℝ)≤(q i).den := by exact_mod_cast (q i).den_pos
  rw [Rat.cast_def,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤(q i).den)]
  apply (div_le_self (abs_nonneg _) hd).trans
  exact_mod_cast (show |(q i).num|≤((2^v:ℕ):ℤ) by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hn))

private lemma hullBox {n : ℕ} (V : Set (Fin n→ℚ)) (hf : V.Finite) (v : ℕ)
    (hv : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (qCast '' V)),
      ∃ q : Fin n→ℚ,qCast q=x ∧ (encVec q).length≤v) :
    ∀ x ∈ convexHull ℝ (qCast '' V),∀ i, |x i|≤(2:ℝ)^v := by
  let P := convexHull ℝ (qCast '' V)
  let b := (2:ℝ)^v
  let box := Set.Icc (fun _ : Fin n=> -b) (fun _=>b)
  have ha : P.extremePoints ℝ ⊆ box := by
    intro x hx; obtain ⟨q,rfl,hq⟩:=hv x hx
    exact ⟨fun i=>(abs_le.mp (magnitude q hq i)).1,fun i=>(abs_le.mp (magnitude q hq i)).2⟩
  have hc : closure (convexHull ℝ (P.extremePoints ℝ))⊆box :=
    closure_minimal (convexHull_min ha (convex_Icc _ _)) isClosed_Icc
  rw [closure_convexHull_extremePoints ((hf.image qCast).isCompact_convexHull ℝ) (convex_convexHull ℝ _)] at hc
  intro x hx i; exact abs_le.mpr ⟨(hc hx).1 i,(hc hx).2 i⟩

private lemma integerGap {n : ℕ} (a : Fin n→ℤ) (b : ℤ) (y : Fin n→ℚ)
    (h : (b:ℝ) < ∑ i,(a i:ℝ)*(y i:ℝ)) :
    1 ≤ (2:ℝ)^(2*(encVec y).length)*((∑ i,(a i:ℝ)*(y i:ℝ))-(b:ℝ)) := by
  obtain ⟨c,r,hc,hcm,_,hr⟩ := clear y le_rfl
  let g := (∑ i,a i*r i)-(c:ℤ)*b
  have he : (g:ℝ)=(c:ℝ)*((∑ i,(a i:ℝ)*(y i:ℝ))-(b:ℝ)) := by
    simp only [g,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sum,hr,mul_sub,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intros; ring
  have hg : 0 < g := by exact_mod_cast (show (0:ℝ)<g by rw [he]; exact mul_pos (by exact_mod_cast hc) (sub_pos.mpr h))
  have hpos : (1:ℝ) ≤ g := by exact_mod_cast (show (1:ℤ)≤g by omega)
  rw [he] at hpos
  exact hpos.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcm) (sub_pos.mpr h).le)

private lemma stable {n : ℕ} (U : ℝ) (hfour : 4≤U) (hn : (n:ℝ)≤U)
    (a y : Fin n→ℝ) (ha : ∀ i,|a i|≤U) (hy : ∀ i,|y i|≤U)
    (e : Fin n→ℝ) (he : ∑ i,e i*e i ≤ (U^6)⁻¹^2) :
    (∑ i,(a i/U^2+e i)*(a i/U^2+e i) ≤ 1) ∧
    ∀ (x : Fin n→ℝ), (∀ i,|x i|≤U) → 1 ≤ U*((∑ i,a i*y i)-(∑ i,a i*x i)) →
      0 < ∑ i,(a i/U^2+e i)*(y i-x i) := by
  have hU : 0<U := by linarith
  have h6 : 0<U^6 := by positivity
  have h2 : 0<U^2 := by positivity
  have de (i) : |e i| ≤ (U^6)⁻¹ := by
    have h := Finset.single_le_sum (f:=fun j=>e j*e j) (fun j _=>mul_self_nonneg (e j)) (Finset.mem_univ i)
    have h0 : 0≤(U^6)⁻¹ := by positivity
    have hh := h.trans he
    nlinarith [sq_abs (e i),abs_nonneg (e i)]
  have h46 : U^2 ≤ U^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have e2 : (U^6)⁻¹ ≤ U/(U^2) := by
    rw [inv_eq_one_div]
    calc
      1/U^6 ≤ 1/U^2 := one_div_le_one_div_of_le h2 h46
      _ ≤ U/U^2 := div_le_div_of_nonneg_right (by linarith) h2.le
  have cc (i) : |a i/U^2+e i| ≤ (2*U)/U^2 := by
    have h := abs_add_le (a i/U^2) (e i)
    rw [abs_div,abs_of_pos h2] at h
    calc
      _ ≤ _ := h
      _ ≤ U/U^2+U/U^2 := add_le_add (div_le_div_of_nonneg_right (ha _) h2.le) ((de _).trans e2)
      _ = _ := by ring
  constructor
  · calc
      _ ≤ ∑ _ : Fin n, ((2*U)/U^2)^2 := Finset.sum_le_sum (fun i _ => by
        have hm := mul_self_le_mul_self (abs_nonneg _) (cc i)
        simpa [←sq, sq_abs] using hm)
      _ = n*((2*U)/U^2)^2 := by simp
      _ ≤ U*((2*U)/U^2)^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ ≤ 1 := by field_simp; nlinarith [mul_nonneg (sq_nonneg U) (sub_nonneg.mpr hfour),
        mul_nonneg (by positivity : 0≤U^3) (sub_nonneg.mpr hfour)]
  · intro x hx hgap
    have err (i) : e i*(y i-x i) ≥ -(2*U/(U^6)) := by
      have hd : |y i-x i| ≤ 2*U := (abs_sub _ _).trans (by linarith [hy i,hx i])
      have hm := mul_le_mul (de i) hd (abs_nonneg _) (inv_nonneg.mpr h6.le)
      rw [←abs_mul] at hm
      have h := (abs_le.mp hm).1
      simpa [div_eq_inv_mul,mul_comm] using h
    have es : -(n*(2*U/(U^6))) ≤ ∑ i,e i*(y i-x i) := by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>err i)
    have en := mul_le_mul_of_nonneg_right hn (by positivity : 0≤2*U/U^6)
    have positive : U*(2*U/U^6) < (1/U)/U^2 := by
      have eq1 : U*(2*U/U^6)=2/U^4 := by field_simp <;> ring
      have eq2 : (1/U)/U^2=1/U^3 := by field_simp <;> ring
      rw [eq1,eq2,div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (by positivity : 0<U^3) (show 0<U-2 by linarith)]
    have hgg : 1/U ≤ (∑ i,a i*y i)-(∑ i,a i*x i) :=
      (div_le_iff₀ hU).mpr (by simpa [mul_comm] using hgap)
    have good := div_le_div_of_nonneg_right hgg h2.le
    have form : (∑ i,(a i/U^2+e i)*(y i-x i)) =
        ((∑ i,a i*y i)-(∑ i,a i*x i))/U^2 + ∑ i,e i*(y i-x i) := by
      simp only [← Finset.sum_sub_distrib,Finset.sum_div,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; ring
    rw [form]; linarith


end PackingDualRadius
open PackingDualRadius

theorem solution {n : ℕ} (V : Set (Fin n → ℚ)) (hV : V.Finite) (v : ℕ)
    (hv : ∀ x ∈ Set.extremePoints ℝ (convexHull ℝ (HMBinPacking.qCast '' V)),
      ∃ q : Fin n → ℚ, HMBinPacking.qCast q = x ∧ (HMBinPacking.encVec q).length ≤ v)
    (y : Fin n → ℚ) (hy : HMBinPacking.qCast y ∉ convexHull ℝ (HMBinPacking.qCast '' V)) :
    let k := (n+1)*(n+1)+1+2*v*(n+1)
    let B := 6*(k+2*(HMBinPacking.encVec y).length+v+n+4)
    ∃ c : Fin n → ℝ, ∀ e : Fin n → ℝ, ∑ i, e i*e i ≤ (((2:ℝ)^B)⁻¹)^2 →
      (∑ i, (c i+e i)*(c i+e i) ≤ 1) ∧
      ∀ x ∈ convexHull ℝ (HMBinPacking.qCast '' V), 0 < ∑ i, (c i+e i)*((y i:ℝ)-x i) := by
  classical
  let k := (n+1)*(n+1)+1+2*v*(n+1)
  let l := (encVec y).length
  let m := k+2*l+v+n+4
  let U := (2:ℝ)^m
  obtain ⟨a,b,ha,hb,hvalid,hbad,_⟩ := RationalPolytope.short_integer_separating_hyperplane V hV v hv (qCast y) hy
  have upow (j : ℕ) (hj : j≤ m) : (2:ℝ)^j≤U := pow_le_pow_right₀ (by norm_num) hj
  have four : 4≤U := by have hh:=upow 2 (by dsimp [m]; omega); norm_num at hh; exact hh
  have hn : (n:ℝ)≤U := by
    apply le_trans _ (upow n (by dsimp [m]; omega))
    exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have coeff (i : Fin n) : |((a i):ℝ)|≤U := by
    apply le_trans _ (upow k (by dsimp [m]; omega))
    have hn := (Nat.lt_size_self (a i).natAbs).le.trans (Nat.pow_le_pow_right (by decide) (ha i))
    exact_mod_cast (show |a i|≤((2^k:ℕ):ℤ) by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hn))
  have query (i) : |(y i:ℝ)|≤U := (magnitude y le_rfl i).trans (upow l (by dsimp [m]; omega))
  have vertex := hullBox V hV v hv
  have hg := integerGap a b y hbad
  have hplus : 0 ≤ (∑ i,(a i:ℝ)*(y i:ℝ))-(b:ℝ) := (sub_pos.mpr hbad).le
  have hdom := mul_le_mul_of_nonneg_right (upow (2*l) (by dsimp [m]; omega)) hplus
  have expo : (2:ℝ)^(6*m)=U^6 := by dsimp [U]; rw [←pow_mul,Nat.mul_comm]
  refine ⟨fun i=>(a i:ℝ)/U^2,?_⟩
  intro e he
  change ∑ i,e i*e i ≤ (((2:ℝ)^(6*m))⁻¹)^2 at he
  rw [expo] at he
  obtain ⟨hi,hcut⟩:=stable U four hn (fun i=>(a i:ℝ)) (fun i=>(y i:ℝ)) coeff query e he
  refine ⟨hi,?_⟩
  intro x hx
  apply hcut x (fun i=>(vertex x hx i).trans (upow v (by dsimp [m]; omega)))
  apply (hg.trans hdom).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [hvalid x hx]

end
