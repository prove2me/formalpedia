-- Prove2me | solution 1 for MFInterchange.theorem_3_8
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:13:19.492343+00:00
-- url     : https://prove2.me/submissions/cf9660b5-5832-4908-824c-79b0b30e75ec

import Theorems.hex_4d.hex_a8.Thm_MFInterchange_theorem_D_7
import Theorems.hex_44.hex_75.Thm_MFInterchange_theorem_D_9
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_9d.hex_ce.Thm_MFInterchange_lemma_2_4
import Theorems.hex_03.hex_76.Thm_MFInterchange_corollary_3_4
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

open MFInterchange Matrix Finset DaviesMFHeis

namespace InterchangePort

/-- Identifying an invariant subspace by a list of linearly independent matrices
identifies all its eigenvalues with those of its coordinate generator. -/
private theorem coordinate_gap {ι V : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] (p : ι → V) (B : Matrix ι ι ℂ) (L : Module.End ℂ V)
    (W : Submodule ℂ V) (hW : W = Submodule.span ℂ (Set.range p))
    (hinj : Function.Injective (fun c : ι → ℂ => ∑ i, c i • p i))
    (hact : ∀ j, L (p j) = ∑ i, B i j • p i) : matGap B = gapOn L W := by
  classical
  let enc (c : ι → ℂ) := ∑ i, c i • p i
  have h0 : enc 0 = 0 := by simp [enc]
  have hsm (z : ℂ) (c : ι → ℂ) : enc (z • c) = z • enc c := by
    simp [enc, Finset.smul_sum, smul_smul]
  have hL (c : ι → ℂ) : L (enc c) = enc (B.toLin' c) := by
    simp only [enc, map_sum, map_smul, hact, Finset.smul_sum, smul_smul,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [mul_comm]))
  have ee : eigsOn B.toLin' ⊤ = eigsOn L W := by
    ext z
    constructor
    · rintro ⟨c, _, hc, he⟩
      refine ⟨enc c, hW ▸ (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, rfl⟩,
        fun e => hc (hinj (e.trans h0.symm)), ?_⟩
      rw [hL, he, hsm]
    · rintro ⟨X, hX, hne, he⟩
      rw [hW] at hX
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
      refine ⟨c, Submodule.mem_top, ?_, hinj ?_⟩
      · rintro rfl
        exact hne h0
      · change enc (B.toLin' c) = enc (z • c)
        rw [← hL, hsm]
        exact he
  unfold matGap gap gapOn
  rw [ee]

theorem diagram_sector_gap {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (G : GellMann d) (β : ℝ) (hβ : 0 < β) :
    matGap (chain G β n) = gapOn (Lloc G β n) (Ad d n) := by
  classical
  have hp (i : Omega d n) := KWSpectrum.Estimator.eq_2_4_projections i
  apply coordinate_gap Pi
  · apply le_antisymm
    · rw [← lemma_2_4 d n hd hn]
      intro X hX
      change ∀ g ∈ _, g * X = X * g
      rintro _ ⟨⟨u,s⟩, rfl⟩
      have hs := (Subalgebra.mem_centralizer_iff ℂ).mp hX.1 _ ⟨s, rfl⟩
      have hu := (Subalgebra.mem_centralizer_iff ℂ).mp hX.2 _ ⟨u, rfl⟩
      rw [Matrix.mul_assoc, hs, ← Matrix.mul_assoc, hu, Matrix.mul_assoc]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      constructor
      · change ∀ g ∈ _, g * Pi i = Pi i * g
        rintro _ ⟨s,rfl⟩
        exact ((hp i).2.2.2.2.2.2.1 s).symm
      · change ∀ g ∈ _, g * Pi i = Pi i * g
        rintro _ ⟨u,rfl⟩
        exact ((hp i).2.2.2.2.2.1 u.val).symm
  · intro c b he
    funext i
    have eval (v : Omega d n → ℂ) :
        Pi i * (∑ j, v j • Pi j) = v i • Pi i := by
      rw [Finset.mul_sum]
      simp_rw [Matrix.mul_smul]
      rw [Finset.sum_eq_single i]
      · rw [show Pi i * Pi i = Pi i from (hp i).2.2.1]
      · intro j _ hj
        rw [show Pi i * Pi j = 0 from (hp i).2.2.2.1 j hj]; simp
      · simp
    have h := congrArg ((Pi i) * ·) he
    rw [eval, eval] at h
    have hz : (c i - b i) • Pi i = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (hp i).1)
  · exact (corollary_3_4 d n hd hn G β hβ).1

end InterchangePort

open MFInterchange
theorem solution (d : ℕ) (hd : 3 ≤ d) :
    (∀ β : ℝ, 0 < β → (β < βmin d ∨ (d : ℝ) < β) → ∃ C : ℝ, ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      DaviesMFHeis.matGap (chain G β n) = DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) ∧
      (((n : ℝ) ^ (-C) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n)) ∧
    (∀ β : ℝ, βmin d < β → β < d → ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      DaviesMFHeis.matGap (chain G β n) = DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) ∧
      ((Real.exp (-(C * n)) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n) ∧
      DaviesMFHeis.matGap (chain G β n) ≤ ((Real.exp (-(c * n)) : ℝ) : EReal)) := by
  constructor
  · intro β hβ hr
    obtain ⟨c, _, h⟩ := theorem_D_9
    exact ⟨c * (d:ℝ)^2, h d hd β hβ hr⟩
  · intro β hlo hhi
    obtain ⟨c,C,hc,hcC,N,hN⟩ := theorem_D_7 d hd β hlo hhi
    have hβ : 0 < β := lt_of_le_of_lt (show 0 ≤ βmin d by
      apply le_csInf (Set.nonempty_Ioi.image _)
      rintro _ ⟨r, hr, rfl⟩
      have hr' := Set.mem_Ioi.mp hr
      have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
      exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.log_nonneg hr'.le)) hlo
    exact ⟨c, C, hc, hcC, max 2 N, fun G n hn =>
      ⟨InterchangePort.diagram_sector_gap (by omega) (by omega) G β hβ,
       hN G n (by omega)⟩⟩
