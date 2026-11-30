-- Prove2me | solution 1 for DualSSD.Duality.Supplement.tailGini_optimal_has_ssdEfficient_corrected
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:19.742882+00:00
-- url     : https://prove2.me/submissions/2c812f7a-0a0a-4b6c-8f96-9d7d42a97c48

import Mathlib
import Definitions.hex_36.hex_15.Def_DualSSD_MeanRisk_gini
import Definitions.hex_83.hex_e0.Def_DualSSD_MeanRisk_ssdEfficient

open DualSSD

open MeasureTheory

/-- Theorem 5.5 (corrected), p. 74. Nonemptiness of Q is explicit. For every lam in (0,1]
the efficient replacement has mean and tail Gini at least those of X; the printed equalities
are asserted for lam<1 only, since at lam=1 their `≤` halves are false. See the supplement's
DISPROOF.md. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ENNReal) [Fact (1 ≤ q)] (hq : 1 < q) (hqtop : q ≠ ⊤)
    (Q : Set (Lp ℝ q P)) (hQconv : Convex ℝ Q) (hQbdd : Bornology.IsBounded Q)
    (hQclosed : IsClosed Q) (hQne : Q.Nonempty)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (∃ X ∈ Q, ∀ Z ∈ Q,
      DualSSD.MeanRisk.mean P ⇑Z - lam * DualSSD.MeanRisk.tailGini P ⇑Z p ≤
        DualSSD.MeanRisk.mean P ⇑X - lam * DualSSD.MeanRisk.tailGini P ⇑X p) ∧
    ∀ X ∈ Q,
      (∀ Z ∈ Q,
        DualSSD.MeanRisk.mean P ⇑Z - lam * DualSSD.MeanRisk.tailGini P ⇑Z p ≤
          DualSSD.MeanRisk.mean P ⇑X - lam * DualSSD.MeanRisk.tailGini P ⇑X p) →
      ∃ Xstar ∈ Q,
        (∀ Z ∈ Q,
          DualSSD.MeanRisk.mean P ⇑Z - lam * DualSSD.MeanRisk.tailGini P ⇑Z p ≤
            DualSSD.MeanRisk.mean P ⇑Xstar - lam * DualSSD.MeanRisk.tailGini P ⇑Xstar p) ∧
        DualSSD.MeanRisk.SSDEfficient P
          ((fun Z : Lp ℝ q P => (⇑Z : Ω → ℝ)) '' Q) ⇑Xstar ∧
        DualSSD.MeanRisk.mean P ⇑X ≤ DualSSD.MeanRisk.mean P ⇑Xstar ∧
        DualSSD.MeanRisk.tailGini P ⇑X p ≤ DualSSD.MeanRisk.tailGini P ⇑Xstar p ∧
        (lam < 1 →
          DualSSD.MeanRisk.mean P ⇑Xstar = DualSSD.MeanRisk.mean P ⇑X ∧
          DualSSD.MeanRisk.tailGini P ⇑Xstar p = DualSSD.MeanRisk.tailGini P ⇑X p) := by
            have pw : ∀ r : ℝ, 1 < r → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
                |a-b|^r ≤ ε*(|a|^r+|b|^r) + C*((|a|^r+|b|^r)/2 - |(a+b)/2|^r) := by
              intro r hr
              have hr0 : 0 < r := by linarith
              have hD : ∀ a b : ℝ, a ≠ b → |(a+b)/2|^r < (|a|^r+|b|^r)/2 := by
                intro a b hab
                by_cases h : |a| = |b|
                · have hab' : a = -b := by
                    rcases abs_eq_abs.mp h with h | h
                    · exact absurd h hab
                    · exact h
                  have hb : b ≠ 0 := by
                    rintro rfl
                    apply hab; simpa using hab'
                  have : (a+b)/2 = 0 := by rw [hab']; ring
                  rw [this, abs_zero, Real.zero_rpow hr0.ne']
                  have := Real.rpow_pos_of_pos (abs_pos.mpr hb) r
                  rw [h]; linarith
                · have h1 : |(a+b)/2|^r ≤ ((1/2:ℝ) * |a| + (1/2) * |b|)^r := by
                    apply Real.rpow_le_rpow (abs_nonneg _) _ hr0.le
                    rw [abs_div, abs_two]
                    have := abs_add_le a b
                    linarith
                  have h2 := (strictConvexOn_rpow hr).2 (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b)) h
                    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
                  simp only [smul_eq_mul] at h2
                  linarith
              have hD0 : ∀ a b : ℝ, |(a+b)/2|^r ≤ (|a|^r+|b|^r)/2 := by
                intro a b
                by_cases h : a = b
                · subst h
                  have : (a+a)/2 = a := by ring
                  rw [this]; linarith
                · exact (hD a b h).le
              intro ε hε
              have hcont : Continuous fun z : ℝ × ℝ => |z.1 - z.2|^r := by
                apply Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)
              have hc1 : Continuous fun z : ℝ × ℝ => (|z.1|^r + |z.2|^r)/2 - |(z.1+z.2)/2|^r := by
                have e1 : Continuous fun z : ℝ × ℝ => |z.1|^r :=
                  Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)
                have e2 : Continuous fun z : ℝ × ℝ => |z.2|^r :=
                  Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)
                have e3 : Continuous fun z : ℝ × ℝ => |(z.1+z.2)/2|^r :=
                  Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr0.le)
                fun_prop
              set K : Set (ℝ × ℝ) := Metric.sphere (0 : ℝ × ℝ) 1 ∩ {z | ε ≤ |z.1 - z.2|^r} with hK
              have hKc : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const hcont)
              have hne : ∀ z ∈ K, z.1 ≠ z.2 := by
                rintro z ⟨_, hz⟩ h
                simp only [Set.mem_ofPred_eq, h, sub_self, abs_zero, Real.zero_rpow hr0.ne'] at hz
                linarith
              obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
                (f := fun z : ℝ × ℝ => |z.1 - z.2|^r / ((|z.1|^r + |z.2|^r)/2 - |(z.1+z.2)/2|^r))
                (hcont.continuousOn.div hc1.continuousOn (fun z hz => by
                  have := hD z.1 z.2 (hne z hz); linarith))
              refine ⟨max C 0, le_max_right _ _, ?_⟩
              have hunit : ∀ u v : ℝ, max |u| |v| = 1 → |u-v|^r ≤ ε*(|u|^r+|v|^r) +
                  max C 0*((|u|^r+|v|^r)/2 - |(u+v)/2|^r) := by
                intro u v huv
                have hd0 : 0 ≤ (|u|^r+|v|^r)/2 - |(u+v)/2|^r := by linarith [hD0 u v]
                have hu0 : 0 ≤ |u|^r := Real.rpow_nonneg (abs_nonneg _) _
                have hv0 : 0 ≤ |v|^r := Real.rpow_nonneg (abs_nonneg _) _
                by_cases hε' : ε ≤ |u-v|^r
                · have hmem : (u,v) ∈ K := by
                    refine ⟨?_, hε'⟩
                    simp [Prod.norm_def, huv]
                  have h1 := hC _ hmem
                  have h2 := hD u v (hne _ hmem)
                  have h3 : |u-v|^r / ((|u|^r + |v|^r)/2 - |(u+v)/2|^r) ≤ C := le_trans (le_abs_self _) h1
                  rw [div_le_iff₀ (by linarith)] at h3
                  have h4 : C * ((|u|^r+|v|^r)/2 - |(u+v)/2|^r) ≤ max C 0 * ((|u|^r+|v|^r)/2 - |(u+v)/2|^r) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
                  have h5 : 0 ≤ ε*(|u|^r+|v|^r) := by positivity
                  linarith
                · have h1 : 1 ≤ |u|^r+|v|^r := by
                    rcases max_choice |u| |v| with h | h
                    · have : |u| = 1 := by rw [← h]; exact huv
                      rw [this, Real.one_rpow]; linarith
                    · have : |v| = 1 := by rw [← h]; exact huv
                      rw [this, Real.one_rpow]; linarith
                  have h2 : 0 ≤ max C 0 * ((|u|^r+|v|^r)/2 - |(u+v)/2|^r) := mul_nonneg (le_max_right _ _) hd0
                  nlinarith
              intro a b
              by_cases h0 : max |a| |b| = 0
              · have ha : a = 0 := by
                  have := le_max_left |a| |b|
                  exact abs_nonpos_iff.mp (by linarith)
                have hb : b = 0 := by
                  have := le_max_right |a| |b|
                  exact abs_nonpos_iff.mp (by linarith)
                subst ha hb
                simp [Real.zero_rpow hr0.ne']
              · have hM : 0 < max |a| |b| := lt_of_le_of_ne (le_trans (abs_nonneg a) (le_max_left _ _)) (Ne.symm h0)
                set M := max |a| |b| with hMdef
                have h1 := hunit (a/M) (b/M) (by
                  rw [abs_div, abs_div, abs_of_pos hM, max_div_div_right hM.le, ← hMdef, div_self hM.ne'])
                have e : ∀ x : ℝ, |x/M|^r = |x|^r / M^r := by
                  intro x
                  rw [abs_div, abs_of_pos hM, Real.div_rpow (abs_nonneg _) hM.le]
                have e1 : a/M - b/M = (a-b)/M := by ring
                have e2 : (a/M + b/M)/2 = ((a+b)/2)/M := by ring
                rw [e1, e2, e, e, e, e] at h1
                have hMr : 0 < M^r := Real.rpow_pos_of_pos hM r
                have h2 := mul_le_mul_of_nonneg_right h1 hMr.le
                have e3 : |a-b|^r/M^r * M^r = |a-b|^r := by field_simp
                have e4 : (ε * (|a|^r/M^r + |b|^r/M^r) + max C 0 * ((|a|^r/M^r+|b|^r/M^r)/2 - |(a+b)/2|^r/M^r)) * M^r
                  = ε*(|a|^r+|b|^r) + max C 0*((|a|^r+|b|^r)/2 - |(a+b)/2|^r) := by field_simp
                rw [e3, e4] at h2
                exact h2
            have nested : ∀ C : ℕ → Set (Lp ℝ q P), Antitone C → (∀ n, (C n).Nonempty) → (∀ n, IsClosed (C n)) →
                (∀ n, Convex ℝ (C n)) → Bornology.IsBounded (C 0) → ∃ x, ∀ n, x ∈ C n := by
              intro C hanti hne hcl hconv hb
              obtain ⟨r, hrdef⟩ : ∃ r, r = q.toReal := ⟨_, rfl⟩
              have hr : 1 < r := by
                rw [hrdef, ← ENNReal.toReal_one]
                exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop).mpr hq
              have hr0 : 0 < r := by linarith
              have hq0 : q ≠ 0 := (lt_trans zero_lt_one hq).ne'
              have hint : ∀ x : Lp ℝ q P, Integrable (fun ω => |x ω|^r) P := by
                intro x
                have := (Lp.memLp x).integrable_norm_rpow hq0 hqtop
                rw [← hrdef] at this
                simpa [Real.norm_eq_abs] using this
              have hN : ∀ x : Lp ℝ q P, ‖x‖^r = ∫ ω, |x ω|^r ∂P := by
                intro x
                have h0 : 0 ≤ ∫ ω, |x ω|^r ∂P := integral_nonneg (fun ω => Real.rpow_nonneg (abs_nonneg _) _)
                rw [Lp.norm_def, (Lp.memLp x).eLpNorm_eq_integral_rpow_norm hq0 hqtop, ← hrdef]
                simp only [Real.norm_eq_abs]
                rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), Real.rpow_inv_rpow h0 hr0.ne']
              have key : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Lp ℝ q P,
                  ‖x-y‖^r ≤ ε*(‖x‖^r+‖y‖^r) + C*((‖x‖^r+‖y‖^r)/2 - ‖(1/2:ℝ)•x+(1/2:ℝ)•y‖^r) := by
                intro ε hε
                obtain ⟨C, hC0, hC⟩ := pw r hr ε hε
                refine ⟨C, hC0, fun x y => ?_⟩
                rw [hN, hN, hN, hN]
                have e1 : ∫ ω, |(x-y : Lp ℝ q P) ω|^r ∂P = ∫ ω, |x ω - y ω|^r ∂P := by
                  apply integral_congr_ae
                  filter_upwards [Lp.coeFn_sub x y] with ω h
                  rw [h]; rfl
                have e2' : (fun ω => |((1/2:ℝ)•x+(1/2:ℝ)•y : Lp ℝ q P) ω|^r) =ᵐ[P] fun ω => |(x ω + y ω)/2|^r := by
                  filter_upwards [Lp.coeFn_add ((1/2:ℝ)•x) ((1/2:ℝ)•y), Lp.coeFn_smul (1/2:ℝ) x, Lp.coeFn_smul (1/2:ℝ) y] with ω h h1 h2
                  rw [h, Pi.add_apply, h1, h2]
                  simp only [Pi.smul_apply, smul_eq_mul]
                  congr 2; ring
                have e2 := integral_congr_ae e2'
                have i2 : Integrable (fun ω => |(x ω + y ω)/2|^r) P := (hint _).congr e2'
                have i1 : Integrable (fun ω => |x ω - y ω|^r) P := (hint (x-y)).congr (by
                  filter_upwards [Lp.coeFn_sub x y] with ω h
                  rw [h]; rfl)
                rw [e1, e2]
                have := integral_mono i1 (((hint x).add (hint y)).const_mul ε |>.add
                  (((((hint x).add (hint y)).div_const 2).sub i2).const_mul C)) (fun ω => hC (x ω) (y ω))
                refine this.trans (le_of_eq ?_)
                simp only [Pi.add_apply, Pi.sub_apply]
                rw [integral_add, integral_const_mul, integral_const_mul, integral_sub, integral_div, integral_add]
                · exact hint x
                · exact hint y
                · exact ((hint x).add (hint y)).div_const 2
                · exact i2
                · exact ((hint x).add (hint y)).const_mul ε
                · exact (((((hint x).add (hint y)).div_const 2).sub i2).const_mul C)
              obtain ⟨R, hR⟩ := hb.exists_norm_le
              set B : ℝ := (max R 0)^r with hB
              have hB0 : 0 ≤ B := Real.rpow_nonneg (le_max_right _ _) _
              have hbd : ∀ n, ∀ x ∈ C n, ‖x‖^r ≤ B := fun n x hx =>
                Real.rpow_le_rpow (norm_nonneg _) ((hR x (hanti (Nat.zero_le n) hx)).trans (le_max_left _ _)) hr0.le
              set m : ℕ → ℝ := fun n => sInf ((fun x : Lp ℝ q P => ‖x‖^r) '' C n) with hm
              have hbb : ∀ n, BddBelow ((fun x : Lp ℝ q P => ‖x‖^r) '' C n) := fun n =>
                ⟨0, by rintro _ ⟨x, _, rfl⟩; exact Real.rpow_nonneg (norm_nonneg _) _⟩
              have hmle : ∀ n, ∀ x ∈ C n, m n ≤ ‖x‖^r := fun n x hx => csInf_le (hbb n) ⟨x, hx, rfl⟩
              have hmB : ∀ n, m n ≤ B := fun n => by
                obtain ⟨x, hx⟩ := hne n
                exact (hmle n x hx).trans (hbd n x hx)
              have hmono : Monotone m := fun i j hij =>
                csInf_le_csInf (hbb i) ((hne j).image _) (Set.image_mono (hanti hij))
              have hbdm : BddAbove (Set.range m) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hmB n⟩
              set M := ⨆ n, m n with hM
              have hmM : ∀ n, m n ≤ M := fun n => le_ciSup hbdm n
              have hlim : Filter.Tendsto m Filter.atTop (nhds M) := tendsto_atTop_ciSup hmono hbdm
              have hx : ∀ n : ℕ, ∃ x ∈ C n, ‖x‖^r < m n + 1/((n:ℝ)+1) := by
                intro n
                have hpos : 0 < 1/((n:ℝ)+1) := by positivity
                obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Real.lt_sInf_add_pos ((hne n).image (fun x : Lp ℝ q P => ‖x‖^r)) hpos
                exact ⟨x, hx, h⟩
              choose x hxC hxlt using hx
              have hcau : CauchySeq x := by
                rw [Metric.cauchySeq_iff']
                intro η hη
                have hη' : 0 < η^r := Real.rpow_pos_of_pos hη r
                have hε : 0 < η^r/(4*(B+1)) := by positivity
                obtain ⟨K, hK0, hK⟩ := key _ hε
                have hl : Filter.Tendsto (fun n : ℕ => K*((M - m n)/2 + 1/((n:ℝ)+1))) Filter.atTop (nhds (K*((M-M)/2+0))) :=
                  (((tendsto_const_nhds.sub hlim).div_const 2).add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul K
                have hl' : K*((M-M)/2+0) < η^r/2 := by
                  rw [sub_self, zero_div, add_zero, mul_zero]; positivity
                obtain ⟨N, hNN⟩ := (hl.eventually (gt_mem_nhds hl')).exists
                refine ⟨N, fun n hn => ?_⟩
                have hxn : x n ∈ C N := hanti hn (hxC n)
                have hmid : m N ≤ ‖(1/2:ℝ)•x n+(1/2:ℝ)•x N‖^r :=
                  hmle N _ (hconv N hxn (hxC N) (by norm_num) (by norm_num) (by norm_num))
                have h1 := hK (x n) (x N)
                have h2 : ‖x n‖^r ≤ M + 1/((N:ℝ)+1) := by
                  have a1 := hxlt n
                  have a2 := hmM n
                  have a3 : 1/((n:ℝ)+1) ≤ 1/((N:ℝ)+1) := Nat.one_div_le_one_div hn
                  linarith
                have h3 := hxlt N
                have h4 : K*((‖x n‖^r+‖x N‖^r)/2 - ‖(1/2:ℝ)•x n+(1/2:ℝ)•x N‖^r) ≤ K*((M - m N)/2 + 1/((N:ℝ)+1)) := by
                  apply mul_le_mul_of_nonneg_left _ hK0
                  linarith
                have h5 : η^r/(4*(B+1)) * (‖x n‖^r+‖x N‖^r) ≤ η^r/2 := by
                  have b1 := hbd n _ (hxC n)
                  have b2 := hbd N _ (hxC N)
                  calc η^r/(4*(B+1)) * (‖x n‖^r+‖x N‖^r) ≤ η^r/(4*(B+1)) * (2*(B+1)) := by
                        apply mul_le_mul_of_nonneg_left _ hε.le
                        linarith
                    _ = η^r/2 := by field_simp; norm_num
                have h6 : ‖x n - x N‖^r < η^r := by linarith
                rw [dist_eq_norm]
                exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hη.le hr0).mp h6
              obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
              refine ⟨y, fun n => (hcl n).mem_of_tendsto hy ?_⟩
              filter_upwards [Filter.eventually_ge_atTop n] with k hk
              exact hanti hk (hxC k)
            have Maxi : ∀ (C : Set (Lp ℝ q P)) (J : Lp ℝ q P → ℝ) (K : ℝ), C.Nonempty → IsClosed C → Convex ℝ C →
                Bornology.IsBounded C → (∀ x y, |J x - J y| ≤ K * ‖x - y‖) →
                (∀ x y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a * J x + b * J y ≤ J (a•x+b•y)) →
                ∃ x ∈ C, ∀ z ∈ C, J z ≤ J x := by
              intro C J K hne hcl hconv hb hL hJ
              have hcont : Continuous J := by
                have : LipschitzWith (Real.toNNReal K) J := by
                  apply LipschitzWith.of_dist_le_mul
                  intro x y
                  rw [Real.dist_eq, dist_eq_norm]
                  refine (hL x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
                  exact Real.le_coe_toNNReal K
                exact this.continuous
              obtain ⟨R, hR⟩ := hb.exists_norm_le
              obtain ⟨x0, hx0⟩ := hne
              have hbd : BddAbove (J '' C) := by
                refine ⟨J x0 + |K| * (R + R), ?_⟩
                rintro _ ⟨x, hx, rfl⟩
                have h1 := (le_abs_self _).trans (hL x x0)
                have h2 : ‖x - x0‖ ≤ R + R := (norm_sub_le _ _).trans (add_le_add (hR x hx) (hR x0 hx0))
                have h3 : K * ‖x - x0‖ ≤ |K| * (R+R) := mul_le_mul (le_abs_self _) h2 (norm_nonneg _) (abs_nonneg _)
                linarith
              set s := sSup (J '' C) with hs
              obtain ⟨x, hx⟩ := nested (fun n : ℕ => C ∩ {x | s - 1/((n:ℝ)+1) ≤ J x})
                (by
                  intro i j hij x hx
                  refine ⟨hx.1, ?_⟩
                  have h1 : s - 1/((j:ℝ)+1) ≤ J x := hx.2
                  have h2 : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) := Nat.one_div_le_one_div hij
                  show s - 1/((i:ℝ)+1) ≤ J x
                  linarith)
                (by
                  intro n
                  have hpos : 0 < 1/((n:ℝ)+1) := by positivity
                  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Real.add_neg_lt_sSup (Set.Nonempty.image J ⟨x0, hx0⟩) (neg_lt_zero.mpr hpos)
                  refine ⟨x, hx, ?_⟩
                  show s - 1/((n:ℝ)+1) ≤ J x
                  linarith)
                (fun n => hcl.inter (isClosed_le continuous_const hcont))
                (by
                  intro n x hx y hy a b ha hb hab
                  refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
                  have h1 : s - 1/((n:ℝ)+1) ≤ J x := hx.2
                  have h2 : s - 1/((n:ℝ)+1) ≤ J y := hy.2
                  have h3 := hJ x y a b ha hb hab
                  show s - 1/((n:ℝ)+1) ≤ J (a•x+b•y)
                  have h4 : s - 1/((n:ℝ)+1) = a * (s - 1/((n:ℝ)+1)) + b * (s - 1/((n:ℝ)+1)) := by
                    rw [← add_mul, hab, one_mul]
                  have h5 := mul_le_mul_of_nonneg_left h1 ha
                  have h6 := mul_le_mul_of_nonneg_left h2 hb
                  linarith)
                (hb.subset Set.inter_subset_left)
              refine ⟨x, (hx 0).1, fun z hz => ?_⟩
              have h1 : J z ≤ s := le_csSup hbd ⟨z, hz, rfl⟩
              have h2 : s ≤ J x := by
                have hl : Filter.Tendsto (fun n : ℕ => s - 1/((n:ℝ)+1)) Filter.atTop (nhds (s - 0)) :=
                  tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
                rw [sub_zero] at hl
                exact le_of_tendsto' hl (fun n => (hx n).2)
              linarith
            have Sf : ∀ X : Ω → ℝ, Measurable X → Integrable X P → ∀ η : ℝ,
                DualSSD.Shared.secondPerformance P X η = ∫ ω, max (η - X ω) 0 ∂P := by
              intro X hXm hX η
              have hi : Integrable (fun ω => max (η - X ω) 0) P := ((integrable_const η).sub hX).sup (integrable_const 0)
              rw [hi.integral_eq_integral_meas_le (Filter.Eventually.of_forall fun ω => le_max_right _ _)]
              unfold DualSSD.Shared.secondPerformance
              have h1 := integral_comp_neg_Iic (-0) (fun t : ℝ => P.real {a | t ≤ max (η - X a) 0})
              rw [neg_neg] at h1
              rw [← h1]
              have h2 := (measurePreserving_sub_right (volume : Measure ℝ) η).setIntegral_preimage_emb
                (MeasurableEquiv.subRight η).measurableEmbedding
                (fun x : ℝ => P.real {a | -x ≤ max (η - X a) 0}) (Set.Iic (-0))
              rw [← h2]
              have h3 : (fun x : ℝ => x - η) ⁻¹' Set.Iic (-0) = Set.Iic η := by
                ext x; simp
              rw [h3, integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
              apply setIntegral_congr_fun measurableSet_Iio
              intro x hx
              have hx' : x < η := hx
              show P.real {ω | X ω ≤ x} = P.real {a | -(x - η) ≤ max (η - X a) 0}
              congr 1
              ext ω
              show X ω ≤ x ↔ -(x-η) ≤ max (η - X ω) 0
              rw [le_max_iff]
              constructor
              · intro h; left; linarith
              · rintro (h | h) <;> linarith
            have Qf : ∀ X : Ω → ℝ, Measurable X → Integrable X P →
                (MonotoneOn (DualSSD.MeanRisk.leftQuantile P X) (Set.Ioo 0 1)) ∧
                IntegrableOn (DualSSD.MeanRisk.leftQuantile P X) (Set.Ioo 0 1) ∧
                (∫ u in Set.Ioo (0:ℝ) 1, DualSSD.MeanRisk.leftQuantile P X u = ∫ ω, X ω ∂P) ∧
                ∀ η : ℝ, ∫ u in Set.Ioo (0:ℝ) 1, max (η - DualSSD.MeanRisk.leftQuantile P X u) 0
                  = ∫ ω, max (η - X ω) 0 ∂P := by
              intro X hXm hX
              set F : ℝ → ℝ := DualSSD.Shared.distFun P X with hF
              set g := DualSSD.MeanRisk.leftQuantile P X with hg
              have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hXm.aemeasurable
              have hFcdf : ∀ x, F x = ProbabilityTheory.cdf (P.map X) x := by
                intro x
                rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hXm measurableSet_Iic]
                rfl
              have hFcdf' : F = ProbabilityTheory.cdf (P.map X) := funext hFcdf
              have hFmono : Monotone F := by rw [hFcdf']; exact ProbabilityTheory.monotone_cdf _
              have hbot : Filter.Tendsto F Filter.atBot (nhds 0) := by
                rw [hFcdf']; exact ProbabilityTheory.tendsto_cdf_atBot _
              have htop : Filter.Tendsto F Filter.atTop (nhds 1) := by
                rw [hFcdf']; exact ProbabilityTheory.tendsto_cdf_atTop _
              have hrc : ∀ x, ContinuousWithinAt F (Set.Ici x) x := by
                rw [hFcdf']; exact fun x => (ProbabilityTheory.cdf (P.map X)).right_continuous x
              have hF0 : ∀ x, 0 ≤ F x := fun x => measureReal_nonneg
              have hF1 : ∀ x, F x ≤ 1 := fun x => measureReal_le_one
              have hne : ∀ u ∈ Set.Ioo (0:ℝ) 1, {η : ℝ | u ≤ F η}.Nonempty := fun u hu =>
                (htop.eventually (lt_mem_nhds hu.2)).exists.imp fun _ h => h.le
              have hbb : ∀ u ∈ Set.Ioo (0:ℝ) 1, BddBelow {η : ℝ | u ≤ F η} := by
                intro u hu
                obtain ⟨b, hb⟩ := (hbot.eventually (gt_mem_nhds hu.1)).exists
                refine ⟨b, fun η hη => ?_⟩
                by_contra h
                push Not at h
                have h1 : u ≤ F η := hη
                have h2 := hFmono h.le
                linarith
              have hgal : ∀ u ∈ Set.Ioo (0:ℝ) 1, ∀ x, g u ≤ x ↔ u ≤ F x := by
                intro u hu x
                constructor
                · intro h
                  have hge : ∀ y, x < y → u ≤ F y := by
                    intro y hy
                    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt (hne u hu) (lt_of_le_of_lt h hy)
                    exact le_trans hz (hFmono hzy.le)
                  have ht : Filter.Tendsto F (nhdsWithin x (Set.Ioi x)) (nhds (F x)) :=
                    (hrc x).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
                  apply ge_of_tendsto ht
                  filter_upwards [self_mem_nhdsWithin] with y hy using hge y hy
                · intro h
                  exact csInf_le (hbb u hu) h
              have hmono : MonotoneOn g (Set.Ioo 0 1) := by
                intro u hu v hv huv
                rw [hgal u hu]
                exact huv.trans ((hgal v hv _).mp le_rfl)
              have hgm : AEMeasurable g (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
                aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono
              have hmap : (volume.restrict (Set.Ioo (0:ℝ) 1)).map g = P.map X := by
                have : IsFiniteMeasure ((volume.restrict (Set.Ioo (0:ℝ) 1)).map g) := by
                  infer_instance
                apply Measure.ext_of_Iic
                intro a
                rw [Measure.map_apply_of_aemeasurable hgm measurableSet_Iic, Measure.map_apply hXm measurableSet_Iic]
                have hres : (volume.restrict (Set.Ioo (0:ℝ) 1)) (g ⁻¹' Set.Iic a) = volume.restrict (Set.Ioo (0:ℝ) 1) (Set.Iic (F a)) := by
                  apply measure_congr
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
                  exact propext (hgal u hu a)
                rw [hres, Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_apply measurableSet_Iic]
                have hset : Set.Iic (F a) ∩ Set.Ioc (0:ℝ) 1 = Set.Ioc 0 (F a) := by
                  ext u
                  constructor
                  · rintro ⟨h1, h2⟩; exact ⟨h2.1, h1⟩
                  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans (hF1 a)⟩
                rw [hset, Real.volume_Ioc, sub_zero]
                show ENNReal.ofReal (P.real {ω | X ω ≤ a}) = P {ω | X ω ≤ a}
                exact ofReal_measureReal
              have hintg : ∀ f : ℝ → ℝ, Measurable f → ∫ u in Set.Ioo (0:ℝ) 1, f (g u) = ∫ ω, f (X ω) ∂P := by
                intro f hf
                rw [← integral_map hgm hf.aestronglyMeasurable, hmap, integral_map hXm.aemeasurable hf.aestronglyMeasurable]
              refine ⟨hmono, ?_, hintg id measurable_id, fun η => hintg (fun x => max (η - x) 0) (by fun_prop)⟩
              have h1 : Integrable (id : ℝ → ℝ) (P.map X) := (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr hX
              rw [← hmap] at h1
              exact (integrable_map_measure aestronglyMeasurable_id hgm).mp h1
            have Conj : ∀ X : Ω → ℝ, Measurable X → Integrable X P →
                (∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ η : ℝ, α * η - DualSSD.Shared.secondPerformance P X η ≤
                  DualSSD.MeanRisk.secondQuantileR P X α) ∧
                (∀ α ∈ Set.Ioo (0:ℝ) 1, ∃ η : ℝ, DualSSD.MeanRisk.secondQuantileR P X α =
                  α * η - DualSSD.Shared.secondPerformance P X η) ∧
                ContinuousOn (DualSSD.MeanRisk.secondQuantileR P X) (Set.Icc 0 1) ∧
                DualSSD.MeanRisk.secondQuantileR P X 1 = DualSSD.MeanRisk.mean P X := by
              intro X hXm hX
              obtain ⟨hmono, hint, hmean, hS⟩ := Qf X hXm hX
              have hS' : ∀ η, DualSSD.Shared.secondPerformance P X η =
                  ∫ u in Set.Ioo (0:ℝ) 1, max (η - DualSSD.MeanRisk.leftQuantile P X u) 0 := fun η => by
                rw [Sf X hXm hX, hS]
              set g := DualSSD.MeanRisk.leftQuantile P X with hg
              have hprim : ∀ α : ℝ, 0 ≤ α → DualSSD.MeanRisk.secondQuantileR P X α = ∫ u in Set.Ioo (0:ℝ) α, g u := by
                intro α hα
                unfold DualSSD.MeanRisk.secondQuantileR
                rw [intervalIntegral.integral_of_le hα, integral_Ioc_eq_integral_Ioo]
              have hmaxint : ∀ η, IntegrableOn (fun u => max (η - g u) 0) (Set.Ioo 0 1) := fun η =>
                ((integrable_const η).sub hint).sup (integrable_const 0)
              have hconst : ∀ α : ℝ, 0 ≤ α → ∀ η : ℝ, ∫ u in Set.Ioo (0:ℝ) α, η = α * η := by
                intro α hα η
                rw [setIntegral_const, Real.volume_real_Ioo_of_le hα]
                simp
              have hsub : ∀ α ∈ Set.Ioo (0:ℝ) 1, Set.Ioo (0:ℝ) α ⊆ Set.Ioo 0 1 := fun α hα =>
                Set.Ioo_subset_Ioo_right hα.2.le
              have hdiff : ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ η, ∫ u in Set.Ioo (0:ℝ) α, (η - g u) =
                  α * η - DualSSD.MeanRisk.secondQuantileR P X α := by
                intro α hα η
                rw [integral_sub (integrable_const η) (hint.mono_set (hsub α hα)), hconst α hα.1.le, hprim α hα.1.le]
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro α hα η
                have h1 : ∫ u in Set.Ioo (0:ℝ) α, (η - g u) ≤ ∫ u in Set.Ioo (0:ℝ) α, max (η - g u) 0 :=
                  integral_mono ((integrable_const η).sub (hint.mono_set (hsub α hα)))
                    ((hmaxint η).mono_set (hsub α hα)) (fun u => le_max_left _ _)
                have h2 : ∫ u in Set.Ioo (0:ℝ) α, max (η - g u) 0 ≤ ∫ u in Set.Ioo (0:ℝ) 1, max (η - g u) 0 :=
                  setIntegral_mono_set (hmaxint η) (Filter.Eventually.of_forall fun u => le_max_right _ _)
                    (hsub α hα).eventuallyLE
                rw [hdiff α hα, ] at h1
                rw [← hS'] at h2
                linarith
              · intro α hα
                refine ⟨g α, ?_⟩
                have h1 : DualSSD.Shared.secondPerformance P X (g α) = ∫ u in Set.Ioo (0:ℝ) α, (g α - g u) := by
                  have e : ∫ u in Set.Ioo (0:ℝ) 1, max (g α - g u) 0 = ∫ u in Set.Ioo (0:ℝ) α, max (g α - g u) 0 := by
                    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo (hsub α hα)
                    rintro u ⟨hu, hu'⟩
                    have hαu : α ≤ u := by
                      by_contra h
                      push Not at h
                      exact hu' ⟨hu.1, h⟩
                    have h9 : g α ≤ g u := hmono hα hu hαu
                    exact max_eq_right (by linarith)
                  rw [hS', e]
                  apply setIntegral_congr_fun measurableSet_Ioo
                  intro u hu
                  have h9 : g u ≤ g α := hmono (hsub α hα hu) hα hu.2.le
                  exact max_eq_left (by linarith)
                rw [h1, hdiff α hα]; ring
              · have h1 : IntegrableOn g (Set.uIcc 0 1) := by
                  rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]; exact hint
                have := intervalIntegral.continuousOn_primitive_interval h1
                rw [Set.uIcc_of_le zero_le_one] at this
                exact this
              · rw [hprim 1 zero_le_one]; exact hmean
            have hq1 : (1 : ENNReal) ≤ q := Fact.out
            have hmeas : ∀ Z : Lp ℝ q P, Measurable (⇑Z : Ω → ℝ) := fun Z => (Lp.stronglyMeasurable Z).measurable
            have hint : ∀ Z : Lp ℝ q P, Integrable (⇑Z : Ω → ℝ) P := fun Z => (Lp.memLp Z).integrable hq1
            have hL1' : ∀ Z : Lp ℝ q P, ∫ ω, |Z ω| ∂P ≤ ‖Z‖ := by
              intro Z
              have e : ∫ ω, |Z ω| ∂P = (eLpNorm (⇑Z) 1 P).toReal := by
                rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (hint Z).aestronglyMeasurable]
                rfl
              rw [e, Lp.norm_def]
              exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top Z)
                (eLpNorm_le_eLpNorm_of_exponent_le hq1 (hint Z).aestronglyMeasurable)
            have hL1 : ∀ X Y : Lp ℝ q P, ∫ ω, |X ω - Y ω| ∂P ≤ ‖X - Y‖ := by
              intro X Y
              refine le_trans (le_of_eq ?_) (hL1' (X - Y))
              apply integral_congr_ae
              filter_upwards [Lp.coeFn_sub X Y] with ω h
              rw [h]; rfl
            have hcomb : ∀ (X Y : Lp ℝ q P) (a b : ℝ), (⇑(a • X + b • Y) : Ω → ℝ) =ᵐ[P] fun ω => a * X ω + b * Y ω := by
              intro X Y a b
              filter_upwards [Lp.coeFn_add (a • X) (b • Y), Lp.coeFn_smul a X, Lp.coeFn_smul b Y] with ω h h1 h2
              rw [h, Pi.add_apply, h1, h2]; rfl
            obtain ⟨S, hSdef⟩ : ∃ S : Lp ℝ q P → ℝ → ℝ, ∀ Z η, S Z η = DualSSD.Shared.secondPerformance P (⇑Z) η :=
              ⟨fun Z η => DualSSD.Shared.secondPerformance P (⇑Z) η, fun _ _ => rfl⟩
            obtain ⟨F, hFdef⟩ : ∃ F : Lp ℝ q P → ℝ → ℝ, ∀ Z, F Z = DualSSD.MeanRisk.secondQuantileR P (⇑Z) :=
              ⟨fun Z => DualSSD.MeanRisk.secondQuantileR P (⇑Z), fun _ => rfl⟩
            obtain ⟨m, hmdef⟩ : ∃ m : Lp ℝ q P → ℝ, ∀ Z, m Z = DualSSD.MeanRisk.mean P (⇑Z) :=
              ⟨fun Z => DualSSD.MeanRisk.mean P (⇑Z), fun _ => rfl⟩
            have hSi : ∀ Z η, S Z η = ∫ ω, max (η - Z ω) 0 ∂P := fun Z η => by
              rw [hSdef, Sf (⇑Z) (hmeas Z) (hint Z) η]
            have hSint : ∀ (Z : Lp ℝ q P) (η : ℝ), Integrable (fun ω => max (η - Z ω) 0) P := fun Z η =>
              ((integrable_const η).sub (hint Z)).sup (integrable_const 0)
            have hSlip : ∀ X Y η, |S X η - S Y η| ≤ ‖X - Y‖ := by
              intro X Y η
              rw [hSi, hSi, ← integral_sub (hSint X η) (hSint Y η)]
              refine (abs_integral_le_integral_abs).trans (le_trans ?_ (hL1 X Y))
              refine integral_mono ((hSint X η).sub (hSint Y η)).abs ((hint X).sub (hint Y)).abs ?_
              intro ω
              show |max (η - X ω) 0 - max (η - Y ω) 0| ≤ |X ω - Y ω|
              refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
              rw [abs_sub_comm (X ω)]
              congr 1; ring
            have hSlipη : ∀ X η η', |S X η - S X η'| ≤ |η - η'| := by
              intro X η η'
              rw [hSi, hSi, ← integral_sub (hSint X η) (hSint X η')]
              refine (abs_integral_le_integral_abs).trans ?_
              have h1 : ∫ ω, |max (η - X ω) 0 - max (η' - X ω) 0| ∂P ≤ ∫ ω, |η - η'| ∂P := by
                refine integral_mono ((hSint X η).sub (hSint X η')).abs (integrable_const _) ?_
                intro ω
                show |max (η - X ω) 0 - max (η' - X ω) 0| ≤ |η - η'|
                refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
                congr 1; ring
              simpa using h1
            have hScont : ∀ X, Continuous (S X) := by
              intro X
              have : LipschitzWith 1 (S X) := by
                apply LipschitzWith.of_dist_le_mul
                intro x y
                rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
                exact hSlipη X x y
              exact this.continuous
            have hScontZ : ∀ η, Continuous (fun Z => S Z η) := by
              intro η
              have : LipschitzWith 1 (fun Z => S Z η) := by
                apply LipschitzWith.of_dist_le_mul
                intro x y
                rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
                exact hSlip x y η
              exact this.continuous
            have hSconv : ∀ X Y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ η, S (a • X + b • Y) η ≤ a * S X η + b * S Y η := by
              intro X Y a b ha hb hab η
              rw [hSi, hSi, hSi, ← integral_const_mul, ← integral_const_mul,
                ← integral_add ((hSint X η).const_mul a) ((hSint Y η).const_mul b)]
              apply integral_mono_ae (hSint _ η) (((hSint X η).const_mul a).add ((hSint Y η).const_mul b))
              filter_upwards [hcomb X Y a b] with ω h
              show max (η - (a • X + b • Y : Lp ℝ q P) ω) 0 ≤ a * max (η - X ω) 0 + b * max (η - Y ω) 0
              rw [h]
              have e1 := mul_le_mul_of_nonneg_left (le_max_left (η - X ω) 0) ha
              have e2 := mul_le_mul_of_nonneg_left (le_max_left (η - Y ω) 0) hb
              have e3 := mul_nonneg ha (le_max_right (η - X ω) 0)
              have e4 := mul_nonneg hb (le_max_right (η - Y ω) 0)
              apply max_le
              · have : η = a * η + b * η := by rw [← add_mul, hab, one_mul]
                linarith
              · linarith
            have hSbd : ∀ Z η, |S Z η| ≤ |η| + ‖Z‖ := by
              intro Z η
              rw [hSi]
              refine (abs_integral_le_integral_abs).trans ?_
              have h1 : ∫ ω, |max (η - Z ω) 0| ∂P ≤ ∫ ω, (|η| + |Z ω|) ∂P := by
                refine integral_mono (hSint Z η).abs ((integrable_const _).add (hint Z).abs) ?_
                intro ω
                show |max (η - Z ω) 0| ≤ |η| + |Z ω|
                rw [abs_of_nonneg (le_max_right _ _)]
                apply max_le
                · exact (le_abs_self _).trans (abs_sub _ _)
                · positivity
              rw [integral_add (integrable_const _) (hint Z).abs] at h1
              have h2 := hL1' Z
              simp only [integral_const, probReal_univ, one_smul] at h1
              linarith
            have hFle : ∀ Z, ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ η, α * η - S Z η ≤ F Z α := fun Z α hα η => by
              rw [hSdef, hFdef]; exact (Conj (⇑Z) (hmeas Z) (hint Z)).1 α hα η
            have hFex : ∀ Z, ∀ α ∈ Set.Ioo (0:ℝ) 1, ∃ η, F Z α = α * η - S Z η := fun Z α hα => by
              obtain ⟨η, h⟩ := (Conj (⇑Z) (hmeas Z) (hint Z)).2.1 α hα
              exact ⟨η, by rw [hSdef, hFdef]; exact h⟩
            have hFcont : ∀ Z, ContinuousOn (F Z) (Set.Icc 0 1) := fun Z => by
              rw [hFdef]; exact (Conj (⇑Z) (hmeas Z) (hint Z)).2.2.1
            have hF1 : ∀ Z, F Z 1 = m Z := fun Z => by
              rw [hFdef, hmdef]; exact (Conj (⇑Z) (hmeas Z) (hint Z)).2.2.2
            have hFlip1 : ∀ X Y, ∀ α ∈ Set.Ioo (0:ℝ) 1, F X α - F Y α ≤ ‖X - Y‖ := by
              intro X Y α hα
              obtain ⟨η, h⟩ := hFex X α hα
              have h1 := hFle Y α hα η
              have h2 := (le_abs_self _).trans (hSlip Y X η)
              rw [norm_sub_rev] at h2
              linarith
            have hFlip : ∀ X Y, ∀ α ∈ Set.Ioo (0:ℝ) 1, |F X α - F Y α| ≤ ‖X - Y‖ := by
              intro X Y α hα
              rw [abs_le]
              have h1 := hFlip1 X Y α hα
              have h2 := hFlip1 Y X α hα
              rw [norm_sub_rev] at h2
              constructor <;> linarith
            have hFconc : ∀ X Y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ α ∈ Set.Ioo (0:ℝ) 1,
                a * F X α + b * F Y α ≤ F (a • X + b • Y) α := by
              intro X Y a b ha hb hab α hα
              obtain ⟨η, h⟩ := hFex X α hα
              obtain ⟨θ, h'⟩ := hFex Y α hα
              have h1 := hFle (a • X + b • Y) α hα (a * η + b * θ)
              -- joint convexity of S in (Z, η)
              have h2 : S (a • X + b • Y) (a * η + b * θ) ≤ a * S X η + b * S Y θ := by
                rw [hSi, hSi, hSi, ← integral_const_mul, ← integral_const_mul,
                  ← integral_add ((hSint X η).const_mul a) ((hSint Y θ).const_mul b)]
                apply integral_mono_ae (hSint _ _) (((hSint X η).const_mul a).add ((hSint Y θ).const_mul b))
                filter_upwards [hcomb X Y a b] with ω h
                show max (a * η + b * θ - (a • X + b • Y : Lp ℝ q P) ω) 0 ≤ a * max (η - X ω) 0 + b * max (θ - Y ω) 0
                rw [h]
                have e1 := mul_le_mul_of_nonneg_left (le_max_left (η - X ω) 0) ha
                have e2 := mul_le_mul_of_nonneg_left (le_max_left (θ - Y ω) 0) hb
                have e3 := mul_nonneg ha (le_max_right (η - X ω) 0)
                have e4 := mul_nonneg hb (le_max_right (θ - Y ω) 0)
                apply max_le <;> linarith
              rw [h, h']
              have h3 : α * (a * η + b * θ) = a * (α * η) + b * (α * θ) := by ring
              linarith
            have hp0 : 0 < p := hp.1
            have hFii : ∀ Z, IntervalIntegrable (F Z) volume 0 p := by
              intro Z
              apply ContinuousOn.intervalIntegrable
              rw [Set.uIcc_of_le hp0.le]
              exact (hFcont Z).mono (Set.Icc_subset_Icc_right hp.2.le)
            obtain ⟨T, hTdef⟩ : ∃ T : Lp ℝ q P → ℝ, ∀ Z, T Z = 2 / p ^ 2 * ∫ α in (0:ℝ)..p, F Z α :=
              ⟨fun Z => 2 / p ^ 2 * ∫ α in (0:ℝ)..p, F Z α, fun _ => rfl⟩
            have hG : ∀ Z : Lp ℝ q P, DualSSD.MeanRisk.tailGini P (⇑Z) p = m Z - T Z := by
              intro Z
              rw [hTdef]
              unfold DualSSD.MeanRisk.tailGini
              rw [← hFdef, ← hmdef, intervalIntegral.integral_sub _ (hFii Z), intervalIntegral.integral_const_mul, integral_id]
              · field_simp
                ring
              · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
            have hc0 : 0 ≤ 2 / p ^ 2 := by positivity
            have hmem : ∀ α, α ∈ Set.Ioo (0:ℝ) p → α ∈ Set.Ioo (0:ℝ) 1 := fun α hα => ⟨hα.1, hα.2.trans hp.2⟩
            have hTlip : ∀ X Y, |T X - T Y| ≤ (2 / p ^ 2 * p) * ‖X - Y‖ := by
              intro X Y
              rw [hTdef, hTdef, ← mul_sub, ← intervalIntegral.integral_sub (hFii X) (hFii Y), abs_mul, abs_of_nonneg hc0, mul_assoc]
              apply mul_le_mul_of_nonneg_left _ hc0
              have h1 : ‖∫ α in (0:ℝ)..p, (F X α - F Y α)‖ ≤ ‖X - Y‖ * |p - 0| := by
                apply intervalIntegral.norm_integral_le_of_norm_le_const
                intro α hα
                rw [Set.uIoc_of_le hp0.le] at hα
                exact hFlip X Y α ⟨hα.1, lt_of_le_of_lt hα.2 hp.2⟩
              rw [sub_zero, abs_of_pos hp0, Real.norm_eq_abs] at h1
              linarith
            have hTconc : ∀ X Y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → a * T X + b * T Y ≤ T (a • X + b • Y) := by
              intro X Y a b ha hb hab
              have h1 : a * (∫ α in (0:ℝ)..p, F X α) + b * (∫ α in (0:ℝ)..p, F Y α) ≤ ∫ α in (0:ℝ)..p, F (a • X + b • Y) α := by
                rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                  ← intervalIntegral.integral_add ((hFii X).const_mul a) ((hFii Y).const_mul b)]
                apply intervalIntegral.integral_mono_on_of_le_Ioo hp0.le
                  (((hFii X).const_mul a).add ((hFii Y).const_mul b)) (hFii _)
                intro α hα
                exact hFconc X Y a b ha hb hab α (hmem α hα)
              have h2 := mul_le_mul_of_nonneg_left h1 hc0
              rw [hTdef, hTdef, hTdef]
              linarith
            have hmlip : ∀ X Y, |m X - m Y| ≤ ‖X - Y‖ := by
              intro X Y
              rw [hmdef, hmdef]
              unfold DualSSD.MeanRisk.mean
              rw [← integral_sub (hint X) (hint Y)]
              exact (abs_integral_le_integral_abs).trans (hL1 X Y)
            have hmlin : ∀ X Y (a b : ℝ), m (a • X + b • Y) = a * m X + b * m Y := by
              intro X Y a b
              rw [hmdef, hmdef, hmdef]
              unfold DualSSD.MeanRisk.mean
              rw [integral_congr_ae (hcomb X Y a b), integral_add ((hint X).const_mul a) ((hint Y).const_mul b),
                integral_const_mul, integral_const_mul]
            have hJ : ∀ Z : Lp ℝ q P, DualSSD.MeanRisk.mean P (⇑Z) - lam * DualSSD.MeanRisk.tailGini P (⇑Z) p
                = (1 - lam) * m Z + lam * T Z := by
              intro Z
              rw [hG, ← hmdef]; ring
            have hl1 : 0 ≤ 1 - lam := by linarith
            -- consequences of dominance
            have hdom : ∀ X Y, (∀ η, S Y η ≤ S X η) → m X ≤ m Y ∧ T X ≤ T Y := by
              intro X Y h
              have hF : ∀ α ∈ Set.Ioo (0:ℝ) 1, F X α ≤ F Y α := by
                intro α hα
                obtain ⟨η, h1⟩ := hFex X α hα
                have h2 := hFle Y α hα η
                have h3 := h η
                linarith
              constructor
              · rw [← hF1, ← hF1]
                have hne : (nhdsWithin (1:ℝ) (Set.Ioo 0 1)).NeBot := by
                  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
                  exact ⟨zero_le_one, le_rfl⟩
                have t : ∀ Z, Filter.Tendsto (F Z) (nhdsWithin (1:ℝ) (Set.Ioo 0 1)) (nhds (F Z 1)) := fun Z =>
                  ((hFcont Z) 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
                exact le_of_tendsto_of_tendsto (t X) (t Y) (by filter_upwards [self_mem_nhdsWithin] with α hα using hF α hα)
              · rw [hTdef, hTdef]
                apply mul_le_mul_of_nonneg_left _ hc0
                apply intervalIntegral.integral_mono_on_of_le_Ioo hp0.le (hFii X) (hFii Y)
                exact fun α hα => hF α (hmem α hα)
            simp only [hJ]
            constructor
            · apply Maxi Q (fun Z => (1 - lam) * m Z + lam * T Z) ((1 - lam) + lam * (2 / p ^ 2 * p)) hQne hQclosed hQconv hQbdd
              · intro X Y
                have h1 := hmlip X Y
                have h2 := hTlip X Y
                have e : (1 - lam) * m X + lam * T X - ((1 - lam) * m Y + lam * T Y)
                  = (1 - lam) * (m X - m Y) + lam * (T X - T Y) := by ring
                show |(1 - lam) * m X + lam * T X - ((1 - lam) * m Y + lam * T Y)| ≤ _
                rw [e]
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_nonneg hl1, abs_of_pos hlam0]
                have h3 := mul_le_mul_of_nonneg_left h1 hl1
                have h4 := mul_le_mul_of_nonneg_left h2 hlam0.le
                linarith
              · intro X Y a b ha hb hab
                have h1 := hmlin X Y a b
                have h2 := mul_le_mul_of_nonneg_left (hTconc X Y a b ha hb hab) hlam0.le
                show a * ((1 - lam) * m X + lam * T X) + b * ((1 - lam) * m Y + lam * T Y) ≤
                  (1 - lam) * m (a • X + b • Y) + lam * T (a • X + b • Y)
                rw [h1]
                linarith
            · intro X hXQ hXopt
              obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, DenseRange r := ⟨TopologicalSpace.denseSeq ℝ, TopologicalSpace.denseRange_denseSeq ℝ⟩
              obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ k, w k = (1/2:ℝ)^k / (1 + |r k|) := ⟨_, fun _ => rfl⟩
              have hw0 : ∀ k, 0 < w k := fun k => by rw [hw]; positivity
              have hwle : ∀ k, w k ≤ (1/2:ℝ)^k := fun k => by
                rw [hw]
                apply div_le_self (by positivity)
                linarith [abs_nonneg (r k)]
              have hgeo : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := hasSum_geometric_two
              have hsum : ∀ Z, Summable (fun k => w k * S Z (r k)) := by
                intro Z
                apply Summable.of_norm_bounded (g := fun k => (1/2:ℝ)^k * (1 + ‖Z‖)) (hgeo.summable.mul_right _)
                intro k
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw0 k)]
                have h1 := hSbd Z (r k)
                have h2 : |r k| + ‖Z‖ ≤ (1 + |r k|) * (1 + ‖Z‖) := by
                  have a1 := abs_nonneg (r k)
                  have a2 := norm_nonneg Z
                  nlinarith [mul_nonneg a1 a2]
                calc w k * |S Z (r k)| ≤ w k * ((1 + |r k|) * (1 + ‖Z‖)) :=
                      mul_le_mul_of_nonneg_left (h1.trans h2) (hw0 k).le
                  _ = (1/2:ℝ)^k * (1 + ‖Z‖) := by
                      rw [hw]
                      have : 1 + |r k| ≠ 0 := by positivity
                      field_simp
              set D : Set (Lp ℝ q P) := {Z | Z ∈ Q ∧ ∀ η, S Z η ≤ S X η} with hD
              have hDcl : IsClosed D := by
                have e : D = Q ∩ ⋂ η, {Z | S Z η ≤ S X η} := by
                  ext Z
                  simp [hD]
                rw [e]
                exact hQclosed.inter (isClosed_iInter fun η => isClosed_le (hScontZ η) continuous_const)
              have hDconv : Convex ℝ D := by
                intro Y hY Z hZ a b ha hb hab
                refine ⟨hQconv hY.1 hZ.1 ha hb hab, fun η => ?_⟩
                have h1 := hSconv Y Z a b ha hb hab η
                have h2 := mul_le_mul_of_nonneg_left (hY.2 η) ha
                have h3 := mul_le_mul_of_nonneg_left (hZ.2 η) hb
                have h4 : S X η = a * S X η + b * S X η := by rw [← add_mul, hab, one_mul]
                linarith
              obtain ⟨Xs, hXs, hmax⟩ := Maxi D (fun Z => - ∑' k, w k * S Z (r k)) 2 ⟨X, hXQ, fun _ => le_rfl⟩ hDcl hDconv
                (hQbdd.subset fun Z hZ => hZ.1)
                (by
                  intro Y Z
                  have e : (- ∑' k, w k * S Y (r k)) - (- ∑' k, w k * S Z (r k)) = ∑' k, w k * (S Z (r k) - S Y (r k)) := by
                    have := (hsum Z).tsum_sub (hsum Y)
                    simp only [← mul_sub] at this
                    rw [this]; ring
                  show |(- ∑' k, w k * S Y (r k)) - (- ∑' k, w k * S Z (r k))| ≤ 2 * ‖Y - Z‖
                  rw [e]
                  rw [← Real.norm_eq_abs]
                  apply tsum_of_norm_bounded (hgeo.mul_right ‖Y - Z‖)
                  intro k
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw0 k), abs_sub_comm]
                  exact mul_le_mul (hwle k) (hSlip Y Z (r k)) (abs_nonneg _) (by positivity))
                (by
                  intro Y Z a b ha hb hab
                  show a * (- ∑' k, w k * S Y (r k)) + b * (- ∑' k, w k * S Z (r k)) ≤ - ∑' k, w k * S (a • Y + b • Z) (r k)
                  have h1 : ∑' k, w k * S (a • Y + b • Z) (r k) ≤ ∑' k, (a * (w k * S Y (r k)) + b * (w k * S Z (r k))) := by
                    apply (hsum _).tsum_le_tsum _ (((hsum Y).mul_left a).add ((hsum Z).mul_left b))
                    intro k
                    have := mul_le_mul_of_nonneg_left (hSconv Y Z a b ha hb hab (r k)) (hw0 k).le
                    linarith
                  rw [((hsum Y).mul_left a).tsum_add ((hsum Z).mul_left b), tsum_mul_left, tsum_mul_left] at h1
                  linarith)
              obtain ⟨hmge, hTge⟩ := hdom X Xs hXs.2
              have hopt := hXopt Xs hXs.1
              have h1 := mul_le_mul_of_nonneg_left hmge hl1
              have h2 := mul_le_mul_of_nonneg_left hTge hlam0.le
              have hTeq : T Xs = T X := by
                have : lam * T Xs = lam * T X := by linarith
                exact mul_left_cancel₀ hlam0.ne' this
              refine ⟨Xs, hXs.1, fun Z hZ => by have := hXopt Z hZ; linarith, ?_, ?_, ?_, ?_⟩
              · rintro ⟨_, ⟨Y, hYQ, rfl⟩, hY1, hY2⟩
                have hY1' : ∀ η, S Y η ≤ S Xs η := fun η => by rw [hSdef, hSdef]; exact hY1 η
                have hYD : Y ∈ D := ⟨hYQ, fun η => (hY1' η).trans (hXs.2 η)⟩
                have hle : - ∑' k, w k * S Y (r k) ≤ - ∑' k, w k * S Xs (r k) := hmax Y hYD
                apply hY2
                intro η
                by_contra hcon
                push Not at hcon
                rw [← hSdef, ← hSdef] at hcon
                obtain ⟨k, hk⟩ := hr.exists_mem_open (isOpen_lt (hScont Y) (hScont Xs)) ⟨η, hcon⟩
                have hk' : S Y (r k) < S Xs (r k) := hk
                have hlt : ∑' k, w k * S Y (r k) < ∑' k, w k * S Xs (r k) :=
                  Summable.tsum_lt_tsum (i := k) (fun j => mul_le_mul_of_nonneg_left (hY1' (r j)) (hw0 j).le)
                    (mul_lt_mul_of_pos_left hk' (hw0 k)) (hsum Y) (hsum Xs)
                linarith
              · rw [← hmdef, ← hmdef]; exact hmge
              · rw [hG, hG]; linarith
              · intro hlt
                have hmeq : m Xs = m X := by
                  have h3 : (1 - lam) * m Xs = (1 - lam) * m X := by rw [hTeq] at hopt; linarith
                  exact mul_left_cancel₀ (sub_pos.mpr hlt).ne' h3
                rw [← hmdef, ← hmdef, hG, hG, hmeq, hTeq]
                exact ⟨rfl, rfl⟩
