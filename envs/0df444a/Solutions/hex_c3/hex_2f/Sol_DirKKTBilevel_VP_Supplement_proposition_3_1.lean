-- Prove2me | solution 1 for DirKKTBilevel.VP.Supplement.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:55.569795+00:00
-- url     : https://prove2.me/submissions/82f48a7e-328f-4f18-a794-788795e72f11

import Mathlib
import Definitions.hex_b3.hex_0e.Def_DirKKTBilevel_VP_Model
import Definitions.hex_93.hex_83.Def_DirKKTBilevel_VP_Supplement_Variational
import Definitions.hex_5a.hex_17.Def_DirKKTBilevel_VP_Supplement_Sensitivity

open Filter Topology
open NonconvexSplitting.Shared SetConstrSOC.Directional DirKKTBilevel.VP

open DirKKTBilevel
open DirKKTBilevel.VP
open DirKKTBilevel.VP.Supplement

/-- Proposition 3.1, p. 9: let `con(z̄) ≤ 0`, let `con` be directionally Lipschitz and directionally
differentiable at `z̄` in direction `u` with `d = con'(z̄; u)`, and let `u ∈ L(z̄)` (`d_j ≤ 0` for
every active `j`). If the directional quasi-normality holds at `z̄` in direction `u`, then
`con(z) ≤ 0` satisfies the directional MSCQ at `z̄` in direction `u`. -/
theorem solution {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {q : ℕ} (con : X → E q) (z u : X) (d : E q)
    (hfeas : ∀ j, con z j ≤ 0) (hLip : DirLipschitzAt con z u) (hdir : HasDirDerivAt con z u d)
    (hlin : ∀ j ∈ activeSet con z, d j ≤ 0) (hQN : DirQuasiNormal con z u d) :
    DirMSCQ con z u := by
      obtain ⟨L, ε₀, δ₀, hL, hε₀, hδ₀, hLipz⟩ := hLip
      refine ⟨hfeas, ?_⟩
      by_contra hcon
      -- failure of the error bound
      have hfail : ∀ c : ℝ, 0 < c → ∃ w : X, w - z ∈ dirNbhd c c u ∧
          ∀ v, (∀ j, con v j ≤ 0) → ‖posPart (con w)‖ < c ^ 2 * ‖w - v‖ := by
        intro c hc
        by_contra hno
        push Not at hno
        apply hcon
        refine ⟨1 / c ^ 2, c, c, by positivity, hc, hc, ?_⟩
        intro w hw
        obtain ⟨v, hv, hle⟩ := hno w hw
        refine (Metric.infEDist_le_edist_of_mem (show v ∈ {w | ∀ j, con w j ≤ 0} from hv)).trans ?_
        rw [edist_dist]
        apply ENNReal.ofReal_le_ofReal
        rw [dist_eq_norm]
        have hc2 : 0 < c ^ 2 := by positivity
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc2]
        linarith
      -- geometry of the directional neighbourhood
      have hgeo : ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ → ∀ y : X, ‖y - z - t • u‖ ≤ τ * t →
          y - z ∈ dirNbhd ε₀ δ₀ u := by
        by_cases hu : u = 0
        · subst hu
          refine ⟨min 1 (ε₀ / 2), by positivity, ?_⟩
          intro t ht htτ y hy
          have h1 := min_le_left (1:ℝ) (ε₀ / 2)
          have h2 := min_le_right (1:ℝ) (ε₀ / 2)
          simp only [smul_zero, sub_zero] at hy
          refine ⟨?_, by simp⟩
          have hm0 : 0 ≤ min (1:ℝ) (ε₀ / 2) := by positivity
          have e := mul_le_mul_of_nonneg_left (htτ.trans h1) hm0
          linarith only [hy, e, h2, hε₀]
        · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
          set τ := min 1 (min (ε₀ / (2 * (‖u‖ + 1))) (δ₀ * ‖u‖ / (2 + δ₀))) with hτ
          have hτpos : 0 < τ := by positivity
          refine ⟨τ, hτpos, ?_⟩
          intro t ht htτ y hy
          have h1 : τ ≤ 1 := min_le_left _ _
          have h2 : τ ≤ ε₀ / (2 * (‖u‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
          have h3 : τ ≤ δ₀ * ‖u‖ / (2 + δ₀) := (min_le_right _ _).trans (min_le_right _ _)
          rw [le_div_iff₀ (by positivity)] at h2 h3
          set h := y - z with hh
          have htu : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
          have hab : |‖h‖ - t * ‖u‖| ≤ τ * t := by
            rw [← htu]; exact (abs_norm_sub_norm_le _ _).trans hy
          have hab' := abs_le.mp hab
          refine ⟨?_, ?_⟩
          · have e1 := mul_le_mul_of_nonneg_right h1 ht.le
            have e2 := mul_le_mul_of_nonneg_right htτ (show 0 ≤ ‖u‖ + 1 by positivity)
            linarith only [e1, e2, h2, hab'.2, hε₀]
          · have key : ‖u‖ • h - ‖h‖ • u = ‖u‖ • (h - t • u) - (‖h‖ - t * ‖u‖) • u := by
              rw [smul_sub ‖u‖ h, sub_smul, smul_smul, mul_comm t]; abel
            rw [key]
            calc ‖‖u‖ • (h - t • u) - (‖h‖ - t * ‖u‖) • u‖
                ≤ ‖‖u‖ • (h - t • u)‖ + ‖(‖h‖ - t * ‖u‖) • u‖ := norm_sub_le _ _
              _ = ‖u‖ * ‖h - t • u‖ + |‖h‖ - t * ‖u‖| * ‖u‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg hun.le, Real.norm_eq_abs]
              _ ≤ ‖u‖ * (τ * t) + (τ * t) * ‖u‖ := by gcongr
              _ = (2 * τ * t) * ‖u‖ := by ring
              _ ≤ (δ₀ * ‖h‖) * ‖u‖ := by
                  have : 2 * τ * t ≤ δ₀ * ‖h‖ := by
                    have e1 : δ₀ * (t * ‖u‖ - τ * t) ≤ δ₀ * ‖h‖ :=
                      mul_le_mul_of_nonneg_left (by linarith only [hab'.1]) hδ₀.le
                    have e2 : τ * (2 + δ₀) * t ≤ δ₀ * ‖u‖ * t := mul_le_mul_of_nonneg_right h3 ht.le
                    linarith only [e1, e2]
                  gcongr
      obtain ⟨τ, hτpos, hgeo⟩ := hgeo
      -- positive part facts
      have hpp : ∀ (a : E q) j, posPart a j = max (a j) 0 := fun a j => rfl
      have hppL : ∀ a b : E q, ‖posPart a - posPart b‖ ≤ ‖a - b‖ := by
        intro a b
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro j _
        have h1 : |max (a j) 0 - max (b j) 0| ≤ |a j - b j| := by
          simpa using abs_max_sub_max_le_abs (a j) (b j) 0
        simp only [PiLp.sub_apply, hpp, Real.norm_eq_abs]
        gcongr
      have hpp0 : ∀ a : E q, ‖posPart a‖ = 0 → ∀ j, a j ≤ 0 := by
        intro a ha j
        have h1 : posPart a = 0 := norm_eq_zero.mp ha
        have h2 : posPart a j = 0 := by rw [h1]; rfl
        rw [hpp] at h2
        have := le_max_left (a j) 0
        linarith
      have hinner : ∀ a b : E q, inner ℝ a b = ∑ j, a j * b j := by
        intro a b
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro j _
        simp [mul_comm]
      -- minimal positive component
      have hminpos : ∀ a : E q, ∃ m : ℝ, 0 < m ∧ ∀ j, 0 < a j → m < a j := by
        intro a
        have h1 : ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ j, 0 < a j → m < a j := by
          rw [eventually_all]
          intro j
          by_cases hj : 0 < a j
          · have : ∀ᶠ m in 𝓝 (0:ℝ), m < a j := eventually_lt_nhds hj
            filter_upwards [mem_nhdsWithin_of_mem_nhds this] with m hm _ using hm
          · exact Eventually.of_forall fun m h => absurd h hj
        obtain ⟨m, hm1, hm2⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨m, hm2, hm1⟩
      have hcontOn : ∀ S : Set X, (∀ y ∈ S, y - z ∈ dirNbhd ε₀ δ₀ u) → ContinuousOn con S := by
        intro S hS
        have : LipschitzOnWith (Real.toNNReal L) con S := by
          apply LipschitzOnWith.of_dist_le_mul
          intro a ha b hb
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL.le]
          exact hLipz a b (hS a ha) (hS b hb)
        exact this.continuousOn
      -- Stage 1
      have hstage1 : ∀ σ : ℝ, 0 < σ → ∃ (ξ : E q) (t : ℝ) (x : X) (r : ℝ), ‖ξ‖ = 1 ∧ (∀ j, 0 ≤ ξ j) ∧
          0 < t ∧ t ≤ σ ∧ ‖x - z - t • u‖ ≤ σ * t ∧ 0 < r ∧ r ≤ σ * t ∧
          ∀ y, ‖y - x‖ ≤ r → y - z ∈ dirNbhd ε₀ δ₀ u ∧ (∀ j, 0 < ξ j → 0 < con y j) ∧
            (∑ j, ξ j * con x j) - σ * ‖y - x‖ ≤ ∑ j, ξ j * con y j := by
        intro σ hσ
        obtain ⟨s, hs⟩ : ∃ s, s = min (min σ τ) 1 / 4 := ⟨_, rfl⟩
        have hspos : 0 < s := by rw [hs]; positivity
        have hsσ : 4 * s ≤ σ := by
          have : min (min σ τ) 1 ≤ σ := (min_le_left _ _).trans (min_le_left _ _)
          linarith only [hs, this]
        have hsτ : 4 * s ≤ τ := by
          have : min (min σ τ) 1 ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
          linarith only [hs, this]
        have hs1 : 4 * s ≤ 1 := by
          have : min (min σ τ) 1 ≤ 1 := min_le_right _ _
          linarith only [hs, this]
        -- choose w and t
        have hw : ∃ c : ℝ, 0 < c ∧ c ≤ s ∧ c * (‖u‖ + 1) ≤ s ∧ ∃ (w : X) (t : ℝ), 0 < t ∧ t ≤ s ∧
            ‖w - z - t • u‖ ≤ s * t ∧
            ∀ v, (∀ j, con v j ≤ 0) → ‖posPart (con w)‖ < c ^ 2 * ‖w - v‖ := by
          by_cases hu : u = 0
          · subst hu
            have hcpos : 0 < s ^ 2 := by positivity
            have hcs : s ^ 2 ≤ s := by
              have e := mul_le_mul_of_nonneg_left (show s ≤ 1 by linarith only [hs1, hspos]) hspos.le
              linarith only [e]
            refine ⟨s ^ 2, hcpos, hcs, by simpa using hcs, ?_⟩
            obtain ⟨w, hw, hv⟩ := hfail _ hcpos
            have hne : 0 < ‖w - z‖ := by
              rcases (norm_nonneg (w - z)).eq_or_lt with h | h
              · have := hv z hfeas
                rw [← h, mul_zero] at this
                exact absurd this (not_lt.mpr (norm_nonneg _))
              · exact h
            have hsq : √‖w - z‖ ≤ s := by
              rw [Real.sqrt_le_left hspos.le]
              exact hw.1.le
            refine ⟨w, √‖w - z‖, Real.sqrt_pos.mpr hne, hsq, ?_, hv⟩
            rw [smul_zero, sub_zero]
            calc ‖w - z‖ = √‖w - z‖ * √‖w - z‖ := (Real.mul_self_sqrt hne.le).symm
              _ ≤ s * √‖w - z‖ := by gcongr
          · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
            obtain ⟨c, hc⟩ : ∃ c, c = min (s / (‖u‖ + 1)) (s * ‖u‖) := ⟨_, rfl⟩
            have hcpos : 0 < c := by rw [hc]; positivity
            have hc1 : c ≤ s / (‖u‖ + 1) := by rw [hc]; exact min_le_left _ _
            have hc2 : c ≤ s * ‖u‖ := by rw [hc]; exact min_le_right _ _
            rw [le_div_iff₀ (by positivity)] at hc1
            have hcu0 : 0 ≤ c * ‖u‖ := by positivity
            have hcs : c ≤ s := by linarith only [hc1, hcu0]
            refine ⟨c, hcpos, hcs, hc1, ?_⟩
            obtain ⟨w, hw, hv⟩ := hfail _ hcpos
            have hne : 0 < ‖w - z‖ := by
              rcases (norm_nonneg (w - z)).eq_or_lt with h | h
              · have := hv z hfeas
                rw [← h, mul_zero] at this
                exact absurd this (not_lt.mpr (norm_nonneg _))
              · exact h
            refine ⟨w, ‖w - z‖ / ‖u‖, by positivity, ?_, ?_, hv⟩
            · rw [div_le_iff₀ hun]; exact hw.1.le.trans hc2
            · have key : w - z - (‖w - z‖ / ‖u‖) • u = ‖u‖⁻¹ • (‖u‖ • (w - z) - ‖w - z‖ • u) := by
                rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hun.ne', one_smul, div_eq_inv_mul]
              rw [key, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hun]
              have e1 : ‖u‖ * (s * (‖w - z‖ / ‖u‖)) = s * ‖w - z‖ := by field_simp
              rw [e1]
              refine hw.2.trans ?_
              have e2 : c * ‖u‖ ≤ s := by linarith only [hc1, hcpos]
              have e3 := mul_le_mul_of_nonneg_right e2 hne.le
              linarith only [e3]
        obtain ⟨c, hcpos, hcs, hcu, w, t, htpos, hts, hwt, hv⟩ := hw
        have hc1 : c ≤ 1 := by linarith only [hcs, hs1, hspos]
        have hpnorm : ‖w - z‖ ≤ (‖u‖ + 1) * t := by
          have e : w - z = (w - z - t • u) + t • u := by abel
          calc ‖w - z‖ = ‖(w - z - t • u) + t • u‖ := by rw [← e]
            _ ≤ ‖w - z - t • u‖ + ‖t • u‖ := norm_add_le _ _
            _ ≤ s * t + t * ‖u‖ := by
                rw [norm_smul, Real.norm_of_nonneg htpos.le]; linarith only [hwt]
            _ ≤ (‖u‖ + 1) * t := by
                have e := mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith only [hs1, hspos]) htpos.le
                linarith only [e]
        obtain ⟨lam, hlam⟩ : ∃ lam, lam = ‖posPart (con w)‖ / c := ⟨_, rfl⟩
        have hlamc : c * lam = ‖posPart (con w)‖ := by rw [hlam]; field_simp
        have hlamv : ∀ v, (∀ j, con v j ≤ 0) → lam < c * ‖w - v‖ := by
          intro v hv'
          have := hv v hv'
          rw [hlam, div_lt_iff₀ hcpos]
          linarith only [this]
        have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
        have hlamt : lam ≤ s * t := by
          have h1 := hlamv z hfeas
          have h2 : c * ‖w - z‖ ≤ c * ((‖u‖ + 1) * t) := by gcongr
          have h3 := mul_le_mul_of_nonneg_right hcu htpos.le
          linarith only [h1, h2, h3]
        have hballV : ∀ y, ‖y - w‖ ≤ lam → ‖y - z - t • u‖ ≤ 2 * s * t := by
          intro y hy
          have e : y - z - t • u = (y - w) + (w - z - t • u) := by abel
          rw [e]
          refine (norm_add_le _ _).trans ?_
          linarith only [hy, hlamt, hwt]
        have hst : 0 < s * t := by positivity
        have hballN : ∀ y, ‖y - w‖ ≤ lam → y - z ∈ dirNbhd ε₀ δ₀ u := by
          intro y hy
          apply hgeo t htpos (by linarith only [hts, hsτ, hspos]) y
          refine (hballV y hy).trans ?_
          have e := mul_le_mul_of_nonneg_right hsτ htpos.le
          linarith only [e, hst]
        -- minimizer
        have hcont : ContinuousOn (fun y => ‖posPart (con y)‖ + c * ‖y - w‖) (Metric.closedBall w lam) := by
          have h1 : ContinuousOn con (Metric.closedBall w lam) := by
            apply hcontOn
            intro y hy
            apply hballN
            rwa [← dist_eq_norm]
          have h2 : LipschitzWith 1 (posPart : E q → E q) := by
            apply LipschitzWith.of_dist_le_mul
            intro a b
            simpa [dist_eq_norm] using hppL a b
          have h3 : ContinuousOn (fun y => posPart (con y)) (Metric.closedBall w lam) :=
            h2.continuous.comp_continuousOn h1
          exact h3.norm.add (by fun_prop)
        obtain ⟨x, hxmem, hxmin⟩ := (isCompact_closedBall w lam).exists_isMinOn
          ⟨w, Metric.mem_closedBall_self hlam0⟩ hcont
        have hxw : ‖x - w‖ ≤ lam := by rwa [← dist_eq_norm]
        have hxmin' : ∀ y, ‖y - w‖ ≤ lam →
            ‖posPart (con x)‖ + c * ‖x - w‖ ≤ ‖posPart (con y)‖ + c * ‖y - w‖ := by
          intro y hy
          exact hxmin (show y ∈ Metric.closedBall w lam by rwa [Metric.mem_closedBall, dist_eq_norm])
        have hxpos : 0 < ‖posPart (con x)‖ := by
          rcases (norm_nonneg (posPart (con x))).eq_or_lt with h | h
          · have h1 := hlamv x (hpp0 _ h.symm)
            rw [norm_sub_rev] at h1
            have e0 := norm_nonneg (x - w)
            have e1 := mul_le_mul_of_nonneg_right hc1 e0
            linarith only [h1, e1, hxw]
          · exact h
        have hxlt : ‖x - w‖ < lam := by
          have h1 := hxmin' w (by simpa using hlam0)
          simp only [sub_self, norm_zero, mul_zero, add_zero] at h1
          rw [← hlamc] at h1
          by_contra hge
          push Not at hge
          have e1 := mul_le_mul_of_nonneg_left hge hcpos.le
          linarith only [h1, e1, hxpos]
        obtain ⟨a, ha⟩ : ∃ a, a = posPart (con x) := ⟨_, rfl⟩
        rw [← ha] at hxpos hxmin'
        obtain ⟨m, hm, hmj⟩ := hminpos (con x)
        obtain ⟨r, hrpos, hr1, hr2, hr3, hr4, hr5⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ lam - ‖x - w‖ ∧ r ≤ s * t ∧
            r ≤ ‖a‖ / c ∧ r ≤ 2 * c * ‖a‖ / L ^ 2 ∧ r ≤ m / L := by
          have e1 : 0 < lam - ‖x - w‖ := sub_pos.mpr hxlt
          have e2 : 0 < ‖a‖ / c := div_pos hxpos hcpos
          have e3 : 0 < 2 * c * ‖a‖ / L ^ 2 := by positivity
          have e4 : 0 < m / L := div_pos hm hL
          exact ⟨min (min (lam - ‖x - w‖) (s * t)) (min (min (‖a‖ / c) (2 * c * ‖a‖ / L ^ 2)) (m / L)),
            lt_min (lt_min e1 hst) (lt_min (lt_min e2 e3) e4),
            (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
            (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
            (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
            (min_le_right _ _).trans (min_le_right _ _)⟩
        rw [le_div_iff₀ hcpos] at hr3
        rw [le_div_iff₀ (pow_pos hL 2)] at hr4
        rw [le_div_iff₀ hL] at hr5
        have hapos : ∀ j, 0 < (‖a‖⁻¹ • a) j → 0 < con x j := by
          intro j hj
          rw [PiLp.smul_apply, smul_eq_mul] at hj
          have h1 : 0 < a j := by
            by_contra hno
            push Not at hno
            exact absurd hj (not_lt.mpr
              (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg a)) hno))
          rw [ha, hpp (con x) j] at h1
          by_contra hno
          push Not at hno
          rw [max_eq_right hno] at h1
          exact lt_irrefl _ h1
        have hst2 := mul_le_mul_of_nonneg_right hsσ htpos.le
        have ha0 : ∀ j, 0 ≤ (‖a‖⁻¹ • a) j := by
          intro j
          rw [PiLp.smul_apply, smul_eq_mul, ha, hpp (con x) j]
          exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (le_max_right _ _)
        refine ⟨‖a‖⁻¹ • a, t, x, r, ?_, ha0, htpos, by linarith only [hts, hsσ, hspos], ?_, hrpos, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
        · refine (hballV x hxw).trans ?_
          linarith only [hst2, hst]
        · linarith only [hst2, hst, hr2]
        · intro y hy
          have hyw : ‖y - w‖ ≤ lam := by
            have e : y - w = (y - x) + (x - w) := by abel
            rw [e]
            refine (norm_add_le _ _).trans ?_
            linarith only [hy, hr1]
          have hyN := hballN y hyw
          have hxN := hballN x hxw
          have hconyx : ‖con x - con y‖ ≤ L * ‖y - x‖ := by
            rw [norm_sub_rev y x]
            exact hLipz x y hxN hyN
          have hposy : ∀ j, 0 < (‖a‖⁻¹ • a) j → 0 < con y j := by
            intro j hj
            have h1 := hmj j (hapos j hj)
            have h2 : |con x j - con y j| ≤ ‖con x - con y‖ := by
              have := PiLp.norm_apply_le (con x - con y) j
              simpa using this
            have h3 := (abs_le.mp h2).2
            have h4 : L * ‖y - x‖ ≤ L * r := by gcongr
            linarith only [h1, h2, h3, h4, hconyx, hr5]
          refine ⟨hyN, hposy, ?_⟩
          obtain ⟨b, hb⟩ : ∃ b, b = posPart (con y) := ⟨_, rfl⟩
          have hsx : ∀ y', (∀ j, 0 < (‖a‖⁻¹ • a) j → 0 < con y' j) →
              ∑ j, (‖a‖⁻¹ • a) j * con y' j = ‖a‖⁻¹ * inner ℝ a (posPart (con y')) := by
            intro y' hy'
            rw [hinner, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [hpp (con y') j]
            by_cases hj : 0 < (‖a‖⁻¹ • a) j
            · rw [max_eq_left (hy' j hj).le, PiLp.smul_apply, smul_eq_mul, mul_assoc]
            · have h0 : (‖a‖⁻¹ • a) j = 0 := by
                apply le_antisymm (not_lt.mp hj)
                exact ha0 j
              rw [h0]
              rw [PiLp.smul_apply, smul_eq_mul] at h0
              rw [← mul_assoc, h0]
              simp
          rw [hsx x hapos, hsx y hposy, ← ha, ← hb, real_inner_self_eq_norm_sq]
          have hn := norm_sub_sq_real a b
          have hba : ‖a - b‖ ≤ L * ‖y - x‖ := by rw [ha, hb]; exact (hppL _ _).trans hconyx
          have hmin := hxmin' y hyw
          rw [← hb] at hmin
          have htri : ‖y - w‖ ≤ ‖y - x‖ + ‖x - w‖ := by
            have e : y - w = (y - x) + (x - w) := by abel
            rw [e]; exact norm_add_le _ _
          have hbge : ‖a‖ - c * ‖y - x‖ ≤ ‖b‖ := by
            have e := mul_le_mul_of_nonneg_left htri hcpos.le
            linarith only [e, hmin]
          have hy0 := norm_nonneg (y - x)
          have hca : c * ‖y - x‖ ≤ ‖a‖ := by
            have e := mul_le_mul_of_nonneg_left hy hcpos.le
            linarith only [e, hr3]
          have hb2 : ‖a‖ ^ 2 - 2 * c * ‖y - x‖ * ‖a‖ ≤ ‖b‖ ^ 2 := by
            have : (‖a‖ - c * ‖y - x‖) ^ 2 ≤ ‖b‖ ^ 2 := by
              exact pow_le_pow_left₀ (sub_nonneg.mpr hca) hbge 2
            linarith only [this, sq_nonneg (c * ‖y - x‖)]
          have hab2 : ‖a - b‖ ^ 2 ≤ L ^ 2 * ‖y - x‖ ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hba 2
          have hab3 : L ^ 2 * ‖y - x‖ ^ 2 ≤ 2 * c * ‖a‖ * ‖y - x‖ := by
            have e1 : ‖y - x‖ * L ^ 2 ≤ 2 * c * ‖a‖ :=
              (mul_le_mul_of_nonneg_right hy (sq_nonneg L)).trans hr4
            have e2 := mul_le_mul_of_nonneg_right e1 hy0
            linarith only [e2]
          have hin : ‖a‖ ^ 2 - 2 * c * ‖y - x‖ * ‖a‖ ≤ inner ℝ a b := by
            linarith only [hn, hb2, hab2, hab3]
          have h2c : 2 * c ≤ σ := by linarith only [hcs, hsσ, hcpos]
          calc ‖a‖⁻¹ * ‖a‖ ^ 2 - σ * ‖y - x‖ ≤ ‖a‖⁻¹ * ‖a‖ ^ 2 - 2 * c * ‖y - x‖ := by gcongr
            _ = ‖a‖⁻¹ * (‖a‖ ^ 2 - 2 * c * ‖y - x‖ * ‖a‖) := by field_simp
            _ ≤ ‖a‖⁻¹ * inner ℝ a b := by gcongr
      -- Cluster point
      have hclus : ∃ ζ : E q, ‖ζ‖ = 1 ∧ ∀ σ : ℝ, 0 < σ → ∃ (ξ : E q) (t : ℝ) (x : X) (r : ℝ),
          ‖ζ - ξ‖ ≤ σ ∧ (∀ j, 0 ≤ ξ j) ∧
          0 < t ∧ t ≤ σ ∧ ‖x - z - t • u‖ ≤ σ * t ∧ 0 < r ∧ r ≤ σ * t ∧
          ∀ y, ‖y - x‖ ≤ r → y - z ∈ dirNbhd ε₀ δ₀ u ∧ (∀ j, 0 < ξ j → 0 < con y j) ∧
            (∑ j, ξ j * con x j) - σ * ‖y - x‖ ≤ ∑ j, ξ j * con y j := by
        have hch := fun k : ℕ => hstage1 (1 / ((k : ℝ) + 1)) (by positivity)
        choose ξ t x r h1 h2 h3 h4 h5 h6 h7 h8 using hch
        obtain ⟨ζ, hζ, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E q) 1).tendsto_subseq
          (x := ξ) (fun k => by simpa using h1 k)
        refine ⟨ζ, by simpa using hζ, ?_⟩
        intro σ hσ
        have e1 : ∀ᶠ k in atTop, 1 / (((φ k : ℕ) : ℝ) + 1) < σ :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).eventually
            (gt_mem_nhds hσ)
        have e2 : ∀ᶠ k in atTop, dist (ξ (φ k)) ζ < σ := (Metric.tendsto_nhds.mp hlim) σ hσ
        obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
        have ht := h3 (φ k)
        refine ⟨ξ (φ k), t (φ k), x (φ k), r (φ k), ?_, h2 _, ht, (h4 _).trans hk1.le,
          (h5 _).trans (by gcongr), h6 _, (h7 _).trans (by gcongr), ?_⟩
        · rw [norm_sub_rev, ← dist_eq_norm]; exact hk2.le
        · intro y hy
          obtain ⟨g1, g2, g3⟩ := h8 (φ k) y hy
          refine ⟨g1, g2, le_trans ?_ g3⟩
          gcongr
      obtain ⟨ζ, hζ1, hclus⟩ := hclus
      have hζ0 : ∀ j, 0 ≤ ζ j := by
        intro j
        by_contra hneg
        push Not at hneg
        obtain ⟨ξ, t, x, r, g1, g2, -⟩ := hclus (-ζ j / 2) (by linarith)
        have h2 : |ζ j - ξ j| ≤ ‖ζ - ξ‖ := by
          have := PiLp.norm_apply_le (ζ - ξ) j
          simpa using this
        have h3 := (abs_le.mp h2).1
        have := g2 j
        linarith
      -- Stage 2
      have hstage2 : ∀ σ : ℝ, 0 < σ → ∃ (t : ℝ) (y v : X), 0 < t ∧ t ≤ σ ∧ ‖y - z - t • u‖ ≤ σ * t ∧
          ‖v‖ ≤ σ ∧ y - z ∈ dirNbhd ε₀ δ₀ u ∧ (∀ j, 0 < ζ j → 0 < con y j) ∧
          IsRegularSubgrad (fun z => ((∑ j, ζ j * con z j : ℝ) : EReal)) y v := by
        intro σ hσ
        obtain ⟨m, hm, hmj⟩ := hminpos ζ
        obtain ⟨s, hspos, hs1, hs2, hs3⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ σ / 2 ∧ s ≤ σ / (4 * (1 + L)) ∧ s ≤ m :=
          ⟨min (min (σ / 2) (σ / (4 * (1 + L)))) m, by positivity,
            (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
            min_le_right _ _⟩
        rw [le_div_iff₀ (by positivity)] at hs2
        obtain ⟨ξ, t, x, r, g1, g2, ht, hts, hxt, hr, hrt, hy⟩ := hclus s hspos
        obtain ⟨ψ, hψ⟩ : ∃ ψ : X → ℝ, ψ = fun y => ∑ j, ζ j * con y j := ⟨_, rfl⟩
        obtain ⟨η, hη⟩ : ∃ η, η = s * (1 + L) := ⟨_, rfl⟩
        have hηpos : 0 < η := by rw [hη]; positivity
        have hψlow : ∀ y, ‖y - x‖ ≤ r → ψ x - η * ‖y - x‖ ≤ ψ y := by
          intro y hyr
          obtain ⟨k1, k2, k3⟩ := hy y hyr
          obtain ⟨l1, -, -⟩ := hy x (by simpa using hr.le)
          have e : ψ y - ψ x = (∑ j, ξ j * con y j) - (∑ j, ξ j * con x j)
              + inner ℝ (ζ - ξ) (con y - con x) := by
            rw [hinner, hψ]
            simp only [PiLp.sub_apply]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            ring
          have cs := (abs_le.mp (abs_real_inner_le_norm (ζ - ξ) (con y - con x))).1
          have hl := hLipz y x k1 l1
          have : ‖ζ - ξ‖ * ‖con y - con x‖ ≤ s * (L * ‖y - x‖) := by gcongr
          rw [hη]
          linarith only [e, cs, this, k3]
        obtain ⟨M, hM⟩ : ∃ M, M = 2 * η / r := ⟨_, rfl⟩
        have hMpos : 0 < M := by rw [hM]; positivity
        have hMr : M * r = 2 * η := by rw [hM]; field_simp
        have hcont : ContinuousOn (fun y => ψ y + M * ‖y - x‖ ^ 2) (Metric.closedBall x r) := by
          have h1 : ContinuousOn con (Metric.closedBall x r) := by
            apply hcontOn
            intro y hy'
            exact (hy y (by rwa [← dist_eq_norm])).1
          have h2 : ContinuousOn ψ (Metric.closedBall x r) := by
            have : Continuous (fun a : E q => ∑ j, ζ j * a j) := by fun_prop
            rw [hψ]
            exact this.comp_continuousOn h1
          exact h2.add (by fun_prop)
        obtain ⟨y, hymem, hymin⟩ := (isCompact_closedBall x r).exists_isMinOn
          ⟨x, Metric.mem_closedBall_self hr.le⟩ hcont
        have hyx : ‖y - x‖ ≤ r := by rwa [← dist_eq_norm]
        have hymin' : ∀ y', ‖y' - x‖ ≤ r →
            ψ y + M * ‖y - x‖ ^ 2 ≤ ψ y' + M * ‖y' - x‖ ^ 2 := by
          intro y' hy'
          exact hymin (show y' ∈ Metric.closedBall x r by rwa [Metric.mem_closedBall, dist_eq_norm])
        have hMy : M * ‖y - x‖ ≤ η := by
          have h1 := hymin' x (by simpa using hr.le)
          simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, add_zero] at h1
          have h2 := hψlow y hyx
          rcases (norm_nonneg (y - x)).eq_or_lt with h | h
          · rw [← h, mul_zero]; exact hηpos.le
          · have : M * ‖y - x‖ * ‖y - x‖ ≤ η * ‖y - x‖ := by linarith only [h1, h2]
            exact le_of_mul_le_mul_right this h
        have hylt : ‖y - x‖ < r := by
          by_contra hge
          push Not at hge
          have e := mul_le_mul_of_nonneg_left hge hMpos.le
          linarith only [e, hMr, hMy, hηpos]
        obtain ⟨k1, k2, k3⟩ := hy y hyx
        refine ⟨t, y, -(2 * M) • (y - x), ht, by linarith only [hts, hs1, hσ], ?_, ?_, k1, ?_, ?_⟩
        · have e : y - z - t • u = (y - x) + (x - z - t • u) := by abel
          rw [e]
          refine (norm_add_le _ _).trans ?_
          have e1 := mul_le_mul_of_nonneg_right hs1 ht.le
          linarith only [e1, hyx, hrt, hxt]
        · rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
          linarith only [hMy, hη, hs2, hσ]
        · intro j hj
          apply k2
          have h1 := hmj j hj
          have h2 : |ζ j - ξ j| ≤ ‖ζ - ξ‖ := by
            have := PiLp.norm_apply_le (ζ - ξ) j
            simpa using this
          have h3 := (abs_le.mp h2).2
          linarith
        · refine ⟨EReal.coe_ne_top _, ?_⟩
          intro ε hε
          have hb1 : ∀ᶠ y' in 𝓝 y, ‖y' - x‖ < r := by
            have : Continuous fun y' : X => ‖y' - x‖ := by fun_prop
            exact this.continuousAt.eventually (gt_mem_nhds hylt)
          have hb2 : ∀ᶠ y' in 𝓝 y, ‖y' - y‖ < ε / M := by
            have : Continuous fun y' : X => ‖y' - y‖ := by fun_prop
            apply this.continuousAt.eventually (gt_mem_nhds _)
            simp only [sub_self, norm_zero]
            positivity
          filter_upwards [hb1, hb2] with y' h1 h2
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          have h3 := hymin' y' h1.le
          have e : y' - x = (y - x) + (y' - y) := by abel
          rw [e, norm_add_sq_real] at h3
          rw [lt_div_iff₀ hMpos] at h2
          rw [inner_smul_left]
          simp only [map_neg, map_mul, conj_trivial]
          have h4 : M * ‖y' - y‖ ^ 2 ≤ ε * ‖y' - y‖ := by
            have e1 := mul_le_mul_of_nonneg_right h2.le (norm_nonneg (y' - y))
            linarith only [e1]
          simp only [hψ] at h3
          linarith only [h3, h4]
      -- Sequences
      have hch := fun k : ℕ => hstage2 (1 / ((k : ℝ) + 1)) (by positivity)
      choose t y v ht htσ hyt hvσ hyN hypos hsub using hch
      have hσlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have htlim : Tendsto t atTop (𝓝 0) := squeeze_zero (fun k => (ht k).le) htσ hσlim
      set us : ℕ → X := fun k => (t k)⁻¹ • (y k - z) with hus
      have hyeq : ∀ k, z + t k • us k = y k := by
        intro k
        simp only [hus]
        rw [smul_smul, mul_inv_cancel₀ (ht k).ne', one_smul]; abel
      have husd : ∀ k, ‖us k - u‖ ≤ 1 / ((k : ℝ) + 1) := by
        intro k
        have e : us k - u = (t k)⁻¹ • (y k - z - t k • u) := by
          simp only [hus]
          rw [smul_sub _ (y k - z), smul_smul, inv_mul_cancel₀ (ht k).ne', one_smul]
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg (ht k).le, inv_mul_le_iff₀ (ht k), mul_comm]
        exact hyt k
      have huslim : Tendsto us atTop (𝓝 u) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun k => norm_nonneg _) husd hσlim
      have hylim : Tendsto y atTop (𝓝 z) := by
        have : Tendsto (fun k => z + t k • us k) atTop (𝓝 (z + (0:ℝ) • u)) :=
          tendsto_const_nhds.add (htlim.smul huslim)
        simpa only [hyeq, zero_smul, add_zero] using this
      have hzN : z - z ∈ dirNbhd ε₀ δ₀ u := by
        rw [sub_self]
        exact ⟨by simpa using hε₀, by simp⟩
      have hconlim : Tendsto (fun k => con (y k)) atTop (𝓝 (con z)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h1 : Tendsto (fun k => L * ‖y k - z‖) atTop (𝓝 0) := by
          have := (tendsto_iff_norm_sub_tendsto_zero.mp hylim).const_mul L
          simpa using this
        exact squeeze_zero (fun k => norm_nonneg _) (fun k => hLipz _ _ (hyN k) hzN) h1
      have hcomp : ∀ (f : ℕ → E q) (a : E q), Tendsto f atTop (𝓝 a) → ∀ j,
          Tendsto (fun k => f k j) atTop (𝓝 (a j)) := by
        intro f a hf j
        have : Continuous (fun b : E q => b j) := by fun_prop
        exact (this.tendsto a).comp hf
      have hact : ∀ j, 0 < ζ j → con z j = 0 := by
        intro j hj
        apply le_antisymm (hfeas j)
        exact ge_of_tendsto (hcomp _ _ hconlim j) (Eventually.of_forall fun k => (hypos k j hj).le)
      have hderlim : Tendsto (fun k => (t k)⁻¹ • (con (y k) - con z)) atTop (𝓝 d) := by
        have htw : Tendsto t atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨htlim, Eventually.of_forall fun k => ht k⟩
        have h1 : Tendsto (fun k => (t k)⁻¹ • (con (z + t k • u) - con z)) atTop (𝓝 d) :=
          Tendsto.comp (g := fun t : ℝ => t⁻¹ • (con (z + t • u) - con z)) hdir htw
        have h2 : Tendsto (fun k => (t k)⁻¹ • (con (y k) - con (z + t k • u))) atTop (𝓝 0) := by
          apply squeeze_zero_norm' (a := fun k => L * ‖us k - u‖)
          · have e1 : ∀ᶠ k in atTop, t k < τ := htlim.eventually (gt_mem_nhds hτpos)
            filter_upwards [e1] with k hk
            have hN : z + t k • u - z ∈ dirNbhd ε₀ δ₀ u := by
              apply hgeo (t k) (ht k) hk.le
              have : z + t k • u - z - t k • u = 0 := by abel
              rw [this, norm_zero]
              have := ht k
              positivity
            have hl := hLipz _ _ (hyN k) hN
            have e2 : y k - (z + t k • u) = t k • (us k - u) := by
              rw [← hyeq k, smul_sub]; abel
            rw [e2, norm_smul, Real.norm_of_nonneg (ht k).le] at hl
            rw [norm_smul, norm_inv, Real.norm_of_nonneg (ht k).le, inv_mul_le_iff₀ (ht k)]
            linarith
          · have := (tendsto_iff_norm_sub_tendsto_zero.mp huslim).const_mul L
            simpa using this
        have h3 := h2.add h1
        rw [zero_add] at h3
        refine h3.congr fun k => ?_
        rw [← smul_add]
        congr 1
        abel
      have hd0 : ∀ j, 0 < ζ j → d j = 0 := by
        intro j hj
        apply le_antisymm (hlin j (hact j hj))
        refine ge_of_tendsto (hcomp _ _ hderlim j) (Eventually.of_forall fun k => ?_)
        rw [PiLp.smul_apply, PiLp.sub_apply, hact j hj, sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (ht k).le) (hypos k j hj).le
      have hzd : ∀ j, ζ j = 0 ∨ 0 < ζ j := fun j => (hζ0 j).eq_or_lt.imp Eq.symm id
      apply hQN
      refine ⟨ζ, ?_, hζ0, ?_, ?_, ?_, t, us, ht, htlim, huslim, ?_⟩
      · intro h
        rw [h, norm_zero] at hζ1
        exact zero_ne_one hζ1
      · apply Finset.sum_eq_zero
        intro j _
        rcases hzd j with h | h
        · rw [h, zero_mul]
        · rw [hact j h, mul_zero]
      · apply Finset.sum_eq_zero
        intro j _
        rcases hzd j with h | h
        · rw [h, zero_mul]
        · rw [hd0 j h, mul_zero]
      · refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, t, us, v, ht, htlim, huslim, ?_, ?_, ?_⟩
        · exact squeeze_zero_norm hvσ hσlim
        · simp only [hyeq]
          apply (continuous_coe_real_ereal.tendsto _).comp
          apply tendsto_finsetSum
          intro j _
          exact (hcomp _ _ hconlim j).const_mul _
        · intro k
          rw [hyeq]
          exact hsub k
      · intro k j _ hj
        rw [hyeq]
        exact hypos k j hj
