-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_6_4_expansion
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:16:16.609276+00:00
-- url     : https://prove2.me/submissions/98d6679f-da5b-4a98-b24e-1c002c7afc6f

import Definitions.hex_b9.hex_be.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxG
import Definitions.hex_a9.hex_83.Def_RamanujanLostNotebook_PartI_ch06_ch6GExpansion
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_4_expansion`

Title: Displayed expansion of the algebraic approximation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.4, p. 168, eq. (6.6.11).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
private def e664poly (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c + t * e664poly t cs

private lemma e664bound (t : ℝ) (ht : |t| ≤ 1) (cs : List ℝ) :
    |e664poly t cs| ≤ (cs.map abs).sum := by
  induction cs with
  | nil => simp [e664poly]
  | cons c cs ih =>
    simp only [e664poly, List.map_cons, List.sum_cons]
    calc
      |c + t * e664poly t cs| ≤ |c| + |t * e664poly t cs| := abs_add_le _ _
      _ = |c| + |t| * |e664poly t cs| := by rw [abs_mul]
      _ ≤ |c| + 1 * (cs.map abs).sum := by
        gcongr
      _ = _ := by ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
set_option maxHeartbeats 4000000 in
theorem solution  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      |ch6ApproxG a - ch6GExpansion a| ≤ C / a ^ 12 := by
  refine ⟨1000000, 10^40, by norm_num, by norm_num, ?_⟩
  intro a ha
  have ha0 : 0 < a := by linarith
  have han : a ≠ 0 := ne_of_gt ha0
  let t : ℝ := 1/a
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1/1000000 := by
    dsimp [t]
    apply (div_le_iff₀ ha0).2
    linarith
  have htabs : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  let s : ℝ := Real.sqrt (1+6*t+5*t^2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1+6*t+5*t^2 := by
    apply Real.sq_sqrt
    positivity
  have hslo : 1 ≤ s := by nlinarith [sq_nonneg t]
  have hshi : s ≤ 1+3*t := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s+(1+3*t) by positivity)]
  let S := e664poly t [1, 3, -2, 6, -20, 72, -274, 1086, -4438, 18570, -79174, 342738]
  let P := e664poly t [0, 1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97760]
  let u := 1-t+s
  let v := 1+3*t-s
  let U := 1-t+S
  let V := 1+3*t-S
  have htail : |e664poly t [3, -2, 6, -20, 72, -274, 1086, -4438, 18570, -79174, 342738]| ≤ 1000000 := by
    have h := e664bound t htabs [3, -2, 6, -20, 72, -274, 1086, -4438, 18570, -79174, 342738]
    norm_num at h
    linarith
  have hS : |S-1| ≤ 1 := by
    change |1+t*e664poly t [3, -2, 6, -20, 72, -274, 1086, -4438, 18570, -79174, 342738]-1| ≤ 1
    rw [show 1+t*e664poly t [3, -2, 6, -20, 72, -274, 1086, -4438, 18570, -79174, 342738]-1 = t*e664poly t [3, -2, 6, -20, 72, -274, 1086, -4438, 18570, -79174, 342738] by ring, abs_mul, abs_of_pos ht]
    calc
      _ ≤ (1/1000000 : ℝ)*1000000 := by gcongr
      _ = 1 := by norm_num
  have hS0 : 0 ≤ S := by have h := (abs_le.mp hS).1; linarith
  have hS2 : S ≤ 2 := by have h := (abs_le.mp hS).2; linarith
  have hE : S^2-(1+6*t+5*t^2) = t^12*e664poly t [3004944, -4298040, 13565316, -44926272, 152771508, -524613672, 1792020260, -5982664848, 18997811596, -54271876824, 117469336644] := by
    dsimp [S, e664poly]
    ring
  have hEb : |e664poly t [3004944, -4298040, 13565316, -44926272, 152771508, -524613672, 1792020260, -5982664848, 18997811596, -54271876824, 117469336644]| ≤ 10^12 := by
    have h := e664bound t htabs [3004944, -4298040, 13565316, -44926272, 152771508, -524613672, 1792020260, -5982664848, 18997811596, -54271876824, 117469336644]
    norm_num at h ⊢
    linarith
  have hdiff : |s-S| ≤ 10^12*t^12 := by
    have hprod : |s-S| * (s+S) = t^12 * |e664poly t [3004944, -4298040, 13565316, -44926272, 152771508, -524613672, 1792020260, -5982664848, 18997811596, -54271876824, 117469336644]| := by
      rw [← abs_of_nonneg (show 0 ≤ s+S by positivity), ← abs_mul,
        show (s-S)*(s+S) = -(S^2-(1+6*t+5*t^2)) by nlinarith [hs2],
        hE, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg ht.le _)]
    calc
      |s-S| ≤ |s-S| * (s+S) := by
        nlinarith [mul_nonneg (abs_nonneg (s-S)) (show 0 ≤ s+S-1 by linarith)]
      _ = _ := hprod
      _ ≤ 10^12*t^12 := by
        rw [mul_comm (10^12 : ℝ)]
        gcongr
  have hP : |P| ≤ 1000000 := by
    have h := e664bound t htabs [0, 1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97760]
    norm_num at h
    linarith
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huB : |u| ≤ 4 := by apply abs_le.mpr; dsimp [u]; constructor <;> linarith
  have hvB : |v| ≤ 4 := by apply abs_le.mpr; dsimp [v]; constructor <;> linarith
  have hUB : |U| ≤ 4 := by apply abs_le.mpr; dsimp [U]; constructor <;> linarith
  have hVB : |V| ≤ 4 := by apply abs_le.mpr; dsimp [V]; constructor <;> linarith
  have hR : 2*t*U^3-P*(U^4+2*t*V^3) = t^12*e664poly t [-6871392, -8983088, 713040, -14935104, 65122896, -293333984, 1369870304, -6520966448, 31349158656, -151484773680, 733935358384, -3560551250592, -3364026057808, 10235819815728, -56400377503920, 259933827983760, -1126887285125408, 4699609204233472, -18944912921727200, 73556228737360016, -271702965972331856, 928273425782224800, -2730036401497696544, 5200918447673532896, -12039435512947697152, 22774698021714316768,
      -19865087874744830720, -117673745618349260784, 982623944836428953168, -5063831500139767494496, 21711115563963012135968, -82500487759949937866224, 281635349676557471298928, -859231566429288615464912, 2349385379693198260343664, -6537780426482746010882896, 17843584640382809806708256, -47085664606948689745104416, 118342840785358331343756128, -277749734002154841431159120, 590994789357076623596094336, -1084826701003878321865350480, 1557704876303494942832266128,
      -1348994644242597779624271360] := by
    dsimp [U,V,S,P,e664poly]
    ring
  have hRb : |e664poly t [-6871392, -8983088, 713040, -14935104, 65122896, -293333984, 1369870304, -6520966448, 31349158656, -151484773680, 733935358384, -3560551250592, -3364026057808, 10235819815728, -56400377503920, 259933827983760, -1126887285125408, 4699609204233472, -18944912921727200, 73556228737360016, -271702965972331856, 928273425782224800, -2730036401497696544, 5200918447673532896, -12039435512947697152, 22774698021714316768, -19865087874744830720,
      -117673745618349260784, 982623944836428953168, -5063831500139767494496, 21711115563963012135968, -82500487759949937866224, 281635349676557471298928, -859231566429288615464912, 2349385379693198260343664, -6537780426482746010882896, 17843584640382809806708256, -47085664606948689745104416, 118342840785358331343756128, -277749734002154841431159120, 590994789357076623596094336, -1084826701003878321865350480, 1557704876303494942832266128,
      -1348994644242597779624271360]| ≤ 10^29 := by
    have h := e664bound t htabs [-6871392, -8983088, 713040, -14935104, 65122896, -293333984, 1369870304, -6520966448, 31349158656, -151484773680, 733935358384, -3560551250592, -3364026057808, 10235819815728, -56400377503920, 259933827983760, -1126887285125408, 4699609204233472, -18944912921727200, 73556228737360016, -271702965972331856, 928273425782224800, -2730036401497696544, 5200918447673532896, -12039435512947697152, 22774698021714316768, -19865087874744830720,
        -117673745618349260784, 982623944836428953168, -5063831500139767494496, 21711115563963012135968, -82500487759949937866224, 281635349676557471298928, -859231566429288615464912, 2349385379693198260343664, -6537780426482746010882896, 17843584640382809806708256, -47085664606948689745104416, 118342840785358331343756128, -277749734002154841431159120, 590994789357076623596094336, -1084826701003878321865350480, 1557704876303494942832266128, -1348994644242597779624271360]
    norm_num at h ⊢
    linarith
  have hpow3 (x y : ℝ) (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
      |x^3-y^3| ≤ 48*|x-y| := by
    rw [show x^3-y^3 = (x-y)*(x^2+x*y+y^2) by ring, abs_mul]
    have hh : |x^2+x*y+y^2| ≤ 48 := by
      calc
        _ ≤ |x^2+x*y|+|y^2| := abs_add_le _ _
        _ ≤ (|x^2|+|x*y|)+|y^2| := by
          exact add_le_add (abs_add_le _ _) le_rfl
        _ ≤ 48 := by
          rw [abs_pow, abs_mul, abs_pow]
          calc
            _ ≤ (4:ℝ)^2 + 4*4 + 4^2 := by gcongr
            _ = 48 := by norm_num
    calc
      _ ≤ |x-y| * 48 := by gcongr
      _ = _ := by ring
  have hpow4 : |u^4-U^4| ≤ 256*|u-U| := by
    rw [show u^4-U^4 = (u-U)*(u^3+u^2*U+u*U^2+U^3) by ring, abs_mul]
    have hh : |u^3+u^2*U+u*U^2+U^3| ≤ 256 := by
      calc
        _ ≤ |u^3+u^2*U+u*U^2|+|U^3| := abs_add_le _ _
        _ ≤ (|u^3+u^2*U|+|u*U^2|)+|U^3| := by
          exact add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|u^3|+|u^2*U|)+|u*U^2|)+|U^3| := by gcongr; exact abs_add_le _ _
        _ ≤ 256 := by
          simp only [abs_mul, abs_pow]
          calc
            _ ≤ (((4:ℝ)^3+4^2*4)+4*4^2)+4^3 := by gcongr
            _ = _ := by norm_num
    calc
      _ ≤ |u-U| * 256 := by gcongr
      _ = _ := by ring
  have hdu : |u-U| = |s-S| := by congr 1; dsimp [u,U]; ring
  have hdv : |v-V| = |s-S| := by rw [show v-V = -(s-S) by dsimp [v,V]; ring, abs_neg]
  have h3u := hpow3 u U huB hUB
  have h3v := hpow3 v V hvB hVB
  rw [hdu] at h3u hpow4
  rw [hdv] at h3v
  let D := u^4+2*t*v^3
  have hD : 1 ≤ D := by
    dsimp [D]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hu 4
    have hh : 0 ≤ 2*t*v^3 := by positivity
    norm_num at h
    linarith
  have hD0 : 0 < D := by linarith
  have hres : |2*t*u^3-P*D| ≤ 10^40*t^12 := by
    have heq : 2*t*u^3-P*D =
        (2*t*U^3-P*(U^4+2*t*V^3)) +
        (2*t*(u^3-U^3)-P*(u^4-U^4)-P*(2*t*(v^3-V^3))) := by dsimp [D]; ring
    rw [heq]
    have hA : |2*t*U^3-P*(U^4+2*t*V^3)| ≤ 10^29*t^12 := by
      rw [hR, abs_mul, abs_of_nonneg (pow_nonneg ht.le _), mul_comm (10^29 : ℝ)]
      gcongr
    have hB : |2*t*(u^3-U^3)| ≤ 96*(10^12*t^12) := by
      simp only [abs_mul, abs_of_pos ht, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      calc
        _ ≤ 2*1*(48 * |s-S|) := by gcongr <;> linarith
        _ ≤ 96*(10^12*t^12) := by linarith
    have hC : |P*(u^4-U^4)| ≤ 256000000*(10^12*t^12) := by
      rw [abs_mul]
      calc
        _ ≤ 1000000*(256 * |s-S|) := by gcongr
        _ ≤ _ := by linarith
    have hF : |P*(2*t*(v^3-V^3))| ≤ 96000000*(10^12*t^12) := by
      simp only [abs_mul, abs_of_pos ht, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      calc
        _ ≤ 1000000*(2*1*(48 * |s-S|)) := by gcongr <;> linarith
        _ ≤ _ := by linarith
    calc
      _ ≤ |2*t*U^3-P*(U^4+2*t*V^3)| + |2*t*(u^3-U^3)-P*(u^4-U^4)-P*(2*t*(v^3-V^3))| := abs_add_le _ _
      _ ≤ |2*t*U^3-P*(U^4+2*t*V^3)| + ((|2*t*(u^3-U^3)|+|P*(u^4-U^4)|)+|P*(2*t*(v^3-V^3))|) := by
        apply add_le_add le_rfl
        have hab (x y : ℝ) : |x-y| ≤ |x|+|y| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
        exact (hab _ _).trans (add_le_add (hab _ _) le_rfl)
      _ ≤ _ := by linarith only [hA, hB, hC, hF, pow_nonneg ht.le 12]
  have hsorig : Real.sqrt ((a+1)*(a+5)) = a*s := by
    have hsq : (Real.sqrt ((a+1)*(a+5)))^2 = (a*s)^2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ (a+1)*(a+5)), mul_pow, hs2]
      dsimp [t]
      field_simp
      <;> ring
    have hnon : 0 ≤ a*s := by positivity
    nlinarith [Real.sqrt_nonneg ((a+1)*(a+5))]
  have hG : ch6ApproxG a = 2*t*u^3/D := by
    unfold ch6ApproxG
    rw [hsorig]
    have htu : a*t = 1 := by dsimp [t]; field_simp
    have h1 : a-1+a*s = a*u := by dsimp [u]; nlinarith
    have h2 : a+3-a*s = a*v := by dsimp [v]; nlinarith
    rw [h1,h2]
    have hu0 : u ≠ 0 := by linarith
    have he : a*u/2+(a*v/(a*u))^3 = D/(2*t*u^3) := by
      dsimp [D]
      field_simp [han,hu0,ne_of_gt ht]
      <;> linear_combination u^4 * htu
    rw [he]
    field_simp [ne_of_gt hD0, ne_of_gt ht, hu0] <;> ring
  have hPexp : ch6GExpansion a = P := by
    unfold ch6GExpansion
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    norm_num [Finset.sum_range_zero, P, e664poly, t]
    <;> field_simp
    <;> ring
  rw [hG,hPexp,show 2*t*u^3/D-P = (2*t*u^3-P*D)/D by field_simp [ne_of_gt hD0]]
  rw [abs_div, abs_of_pos hD0]
  calc
    _ ≤ 10^40*t^12 := by
      apply (div_le_iff₀ hD0).2
      exact hres.trans (by nlinarith [mul_nonneg (show 0 ≤ (10:ℝ)^40*t^12 by positivity) (show 0 ≤ D-1 by linarith)])
    _ = _ := by dsimp [t]; rw [div_pow]; ring
