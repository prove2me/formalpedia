-- Prove2me | solution 1 for IsodiamVar.Simplex.Supplement.theorem_1_12
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:24.42024+00:00
-- url     : https://prove2.me/submissions/d3b7bb16-0022-448c-9f06-efb1de3220b0

import Definitions.hex_b6.hex_8f.Def_IsodiamVar_Simplex_Defs

open MeasureTheory

open IsodiamVar
open IsodiamVar.Simplex

/-- Theorem 1.12, p. 7; proof p. 16. Compact K need not be finite or full-dimensional. -/
theorem solution {n : ℕ} (K : Set (E n)) (hK : IsCompact K)
    (hdiam : Metric.diam K = 1) :
    (∃ q : E n, K ⊆ Metric.closedBall q (rn n)) ∧
    ((¬ ∃ q : E n, ∃ r : ℝ, 0 ≤ r ∧ r < rn n ∧ K ⊆ Metric.closedBall q r) →
      ∃ x : Fin (n + 1) → E n, IsRegularSimplex x 1 ∧ Set.range x ⊆ K) := by
        classical
        have hne : K.Nonempty := by
          rcases K.eq_empty_or_nonempty with h | h
          · rw [h, Metric.diam_empty] at hdiam; norm_num at hdiam
          · exact h
        obtain ⟨x₀, hx₀⟩ := hne
        have hKb := hK.isBounded
        have hdK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1 := fun x hx y hy =>
          hdiam ▸ Metric.dist_le_diam_of_mem hKb hx hy
        set F : E n → ℝ := fun q => sSup ((fun x => dist x q) '' K) with hF
        have hFbdd : ∀ q, BddAbove ((fun x => dist x q) '' K) := fun q =>
          (hK.image (continuous_id.dist continuous_const)).bddAbove
        have hFne : ∀ q, ((fun x => dist x q) '' K).Nonempty := fun q => ⟨_, x₀, hx₀, rfl⟩
        have hFge : ∀ q, ∀ x ∈ K, dist x q ≤ F q := fun q x hx => le_csSup (hFbdd q) ⟨x, hx, rfl⟩
        have hFle : ∀ q r, (∀ x ∈ K, dist x q ≤ r) → F q ≤ r := fun q r h =>
          csSup_le (hFne q) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
        have hFlip : LipschitzWith 1 F := LipschitzWith.of_le_add (fun q q' => hFle q _ (fun x hx => by
          linarith [hFge q' x hx, dist_triangle x q' q, dist_comm q' q]))
        obtain ⟨c, hcB, hcmin⟩ := (isCompact_closedBall x₀ 1).exists_isMinOn
          ⟨x₀, Metric.mem_closedBall_self zero_le_one⟩ hFlip.continuous.continuousOn
        have hFx₀ : F x₀ ≤ 1 := hFle x₀ 1 (fun x hx => hdK x hx x₀ hx₀)
        have hglob : ∀ q, F c ≤ F q := by
          intro q
          by_cases hq : q ∈ Metric.closedBall x₀ 1
          · exact isMinOn_iff.mp hcmin q hq
          · have h1 : 1 < dist q x₀ := by
              rw [Metric.mem_closedBall] at hq; push_neg at hq; exact hq
            have h2 := hFge q x₀ hx₀
            have h3 := isMinOn_iff.mp hcmin x₀ (Metric.mem_closedBall_self zero_le_one)
            rw [dist_comm] at h2
            linarith
        set R := F c with hR
        have hcR : ∀ x ∈ K, dist x c ≤ R := hFge c
        have hmin : ∀ q r, (∀ x ∈ K, dist x q ≤ r) → R ≤ r := fun q r h => (hglob q).trans (hFle q r h)
        have hR0 : 0 ≤ R := (dist_nonneg).trans (hcR x₀ hx₀)
        clear_value R
        set S : Set (E n) := {x | x ∈ K ∧ dist x c = R} with hSdef
        have hSc : IsCompact S :=
          hK.inter_right (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
        set P : Set ((Fin (n+1) → ℝ) × (Fin (n+1) → E n)) :=
          stdSimplex ℝ (Fin (n+1)) ×ˢ Set.univ.pi (fun _ => S) with hPdef
        set Φ : (Fin (n+1) → ℝ) × (Fin (n+1) → E n) → E n := fun p => ∑ i, p.1 i • p.2 i with hΦdef
        have hPc : IsCompact P := (isCompact_stdSimplex _ _).prod (isCompact_univ_pi (fun _ => hSc))
        have hΦc : Continuous Φ := continuous_finsetSum _ (fun i _ =>
          ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))
        have hCcl : IsClosed (Φ '' P) := (hPc.image hΦc).isClosed
        have hhull : convexHull ℝ S ⊆ Φ '' P := by
          intro x hx
          obtain ⟨ι, _, z, w, hzS, hai, hwpos, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
          have hcard : Fintype.card ι ≤ Fintype.card (Fin (n + 1)) := by
            have h1 := hai.card_le_finrank_succ
            have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
            rw [finrank_euclideanSpace_fin] at h2
            simp only [Fintype.card_fin]
            omega
          obtain ⟨e⟩ : Nonempty (ι ↪ Fin (n+1)) := Function.Embedding.nonempty_of_card_le hcard
          have hιne : Nonempty ι := by
            by_contra h
            rw [not_nonempty_iff] at h
            simp at hw1
          obtain ⟨i₀⟩ := hιne
          have hsumext : ∀ {M : Type} [AddCommMonoid M] (g : Fin (n+1) → M),
              (∀ k, (¬ ∃ i, e i = k) → g k = 0) → ∑ k, g k = ∑ i, g (e i) := by
            intro M _ g hg
            rw [← Finset.sum_map Finset.univ e g]
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk
            apply hg
            rintro ⟨i, rfl⟩
            exact hk (Finset.mem_map_of_mem e (Finset.mem_univ i))
          refine ⟨(Function.extend e w 0, Function.extend e z (fun _ => z i₀)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro k
            by_cases hk : ∃ i, e i = k
            · obtain ⟨i, rfl⟩ := hk
              dsimp only; rw [e.injective.extend_apply]; exact (hwpos i).le
            · dsimp only; rw [Function.extend_apply' _ _ _ hk]; simp
          · rw [hsumext]
            · simp only [e.injective.extend_apply]; exact hw1
            · intro k hk; dsimp only; rw [Function.extend_apply' _ _ _ hk]; simp
          · rw [Set.mem_univ_pi]
            intro k
            by_cases hk : ∃ i, e i = k
            · obtain ⟨i, rfl⟩ := hk
              dsimp only; rw [e.injective.extend_apply]; exact hzS ⟨i, rfl⟩
            · dsimp only; rw [Function.extend_apply' _ _ _ hk]; exact hzS ⟨i₀, rfl⟩
          · show ∑ k, _ = x
            rw [hsumext]
            · simp only [e.injective.extend_apply]; exact hwz
            · intro k hk; dsimp only; rw [Function.extend_apply' _ _ _ hk]; simp
        have hcC : c ∈ Φ '' P := by
          by_contra hcn
          have hcl : c ∉ closure (convexHull ℝ S) := fun h => hcn (closure_minimal hhull hCcl h)
          obtain ⟨f, u, hfu, hfb⟩ :=
            geometric_hahn_banach_point_closed (convex_convexHull ℝ S).closure isClosed_closure hcl
          set δ := u - f c with hδdef
          have hδ : 0 < δ := by rw [hδdef]; linarith
          have hfS : ∀ x ∈ S, δ < f (x - c) := fun x hx => by
            have := hfb x (subset_closure (subset_convexHull ℝ S hx))
            rw [map_sub]; linarith
          set w := (InnerProductSpace.toDual ℝ (E n)).symm f with hwdef
          have hw : ∀ y, inner ℝ w y = f y := fun y => InnerProductSpace.toDual_symm_apply
          set ψ : E n → ℝ := fun x => max (R^2 - ‖x - c‖^2) (f (x - c) - δ/2) with hψdef
          have hψc : Continuous ψ := by
            apply Continuous.max
            · exact continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)
            · exact (f.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const
          have hψpos : ∀ x ∈ K, 0 < ψ x := by
            intro x hx
            rcases (hcR x hx).lt_or_eq with h | h
            · rw [dist_eq_norm] at h; apply lt_max_of_lt_left
              nlinarith [norm_nonneg (x - c)]
            · apply lt_max_of_lt_right; have := hfS x ⟨hx, h⟩; linarith
          obtain ⟨x₁, hx₁, hx₁min⟩ := hK.exists_isMinOn ⟨x₀, hx₀⟩ hψc.continuousOn
          set η := ψ x₁ with hηdef
          have hη : 0 < η := hψpos x₁ hx₁
          have hψη : ∀ x ∈ K, η ≤ ψ x := fun x hx => isMinOn_iff.mp hx₁min x hx
          clear_value η
          set M := 2 * R * ‖w‖ + ‖w‖^2 with hMdef
          have hM : 0 ≤ M := by positivity
          set t := min 1 (min (η / (2 * (M + 1))) (δ / (2 * (‖w‖^2 + 1)))) with htdef
          have ht0 : 0 < t := by
            apply lt_min one_pos; apply lt_min <;> apply div_pos <;> positivity
          have ht1 : t ≤ 1 := min_le_left _ _
          have ht2 : t * (M+1) ≤ η/2 := by
            have : t ≤ η / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
            rw [le_div_iff₀ (by positivity)] at this; linarith
          have ht3 : t * (‖w‖^2+1) ≤ δ/2 := by
            have : t ≤ δ / (2 * (‖w‖^2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
            rw [le_div_iff₀ (by positivity)] at this; linarith
          clear_value t
          set ε := min (η/2) (t * δ / 2) with hεdef
          have hε : 0 < ε := lt_min (by linarith) (by positivity)
          have hbound : ∀ x ∈ K, ‖x - (c + t • w)‖^2 ≤ R^2 - ε := by
            intro x hx
            have hexp : ‖x - (c + t • w)‖^2 = ‖x - c‖^2 - 2 * t * f (x - c) + t^2 * ‖w‖^2 := by
              rw [show x - (c + t • w) = (x - c) - t • w by abel, norm_sub_sq_real,
                real_inner_smul_right, real_inner_comm, hw, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
              ring
            have hxc : ‖x - c‖ ≤ R := by rw [← dist_eq_norm]; exact hcR x hx
            have hxc2 : ‖x - c‖^2 ≤ R^2 := by
              have := norm_nonneg (x - c); nlinarith
            have hε1 : ε ≤ η / 2 := min_le_left _ _
            have hε2 : ε ≤ t * δ / 2 := min_le_right _ _
            have hw2 : 0 ≤ ‖w‖^2 := by positivity
            have htt : t^2 * ‖w‖^2 ≤ t * ‖w‖^2 := by
              have : t^2 ≤ t := by nlinarith
              exact mul_le_mul_of_nonneg_right this hw2
            rcases le_max_iff.mp (hψη x hx) with h | h
            · have hfx : -(f (x - c)) ≤ ‖w‖ * R := by
                rw [← hw]
                have h1 := abs_real_inner_le_norm w (x - c)
                have h2 := (abs_le.mp h1).1
                have h3 : ‖w‖ * ‖x - c‖ ≤ ‖w‖ * R := mul_le_mul_of_nonneg_left hxc (norm_nonneg _)
                linarith
              have h4 : -(2 * t * f (x - c)) ≤ 2 * t * (‖w‖ * R) := by
                have := mul_le_mul_of_nonneg_left hfx (by linarith : (0:ℝ) ≤ 2 * t)
                linarith
              have h5 : t * M ≤ t * (M + 1) := by nlinarith
              rw [hexp]
              have : t * M = 2 * t * (‖w‖ * R) + t * ‖w‖^2 := by rw [hMdef]; ring
              linarith
            · have hf2 : δ / 2 ≤ f (x - c) := by linarith
              have h4 : 2 * t * (δ / 2) ≤ 2 * t * f (x - c) :=
                mul_le_mul_of_nonneg_left hf2 (by linarith)
              have h5 : t^2 * ‖w‖^2 ≤ t * (δ / 2) := by
                have h6 : t * (‖w‖^2+1) = t*‖w‖^2 + t := by ring
                have : t * ‖w‖^2 ≤ δ / 2 := by linarith
                have h7 := mul_le_mul_of_nonneg_left this ht0.le
                have h8 : t^2 * ‖w‖^2 = t * (t * ‖w‖^2) := by ring
                rw [h8]; exact h7
              rw [hexp]
              linarith
          have hle := hmin (c + t • w) (Real.sqrt (R^2 - ε)) (fun x hx => by
            have hb := hbound x hx
            rw [dist_eq_norm]
            exact (Real.le_sqrt (norm_nonneg _) (le_trans (by positivity) hb)).mpr hb)
          have hsq : R^2 ≤ R^2 - ε := by
            have hpos : 0 ≤ R^2 - ε := by
              exact le_trans (by positivity) (hbound x₀ hx₀)
            exact (Real.le_sqrt hR0 hpos).mp hle
          linarith
        obtain ⟨⟨W, Z⟩, ⟨hW, hZ⟩, hcWZ⟩ := hcC
        have hWnn : ∀ i, 0 ≤ W i := hW.1
        have hW1 : ∑ i, W i = 1 := hW.2
        have hZS : ∀ i, Z i ∈ S := Set.mem_univ_pi.mp hZ
        have hWZ : ∑ i, W i • Z i = c := hcWZ
        have hnormZ : ∀ i, ‖Z i - c‖ = R := fun i => by rw [← dist_eq_norm]; exact (hZS i).2
        have hsum0 : ∑ i, W i • (Z i - c) = 0 := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hW1, one_smul, hWZ, sub_self]
        have hsq2 : ∀ j, ∑ i, W i * ‖Z i - Z j‖^2 = 2 * R^2 := by
          intro j
          have hinner0 : ∑ i, W i * inner ℝ (Z i - c) (Z j - c) = 0 := by
            have := congrArg (fun v => inner ℝ v (Z j - c)) hsum0
            simpa [sum_inner, real_inner_smul_left] using this
          have key : ∀ i, ‖Z i - Z j‖^2 = 2*R^2 - 2 * inner ℝ (Z i - c) (Z j - c) := by
            intro i
            have := norm_sub_sq_real (Z i - c) (Z j - c)
            rw [show Z i - c - (Z j - c) = Z i - Z j by abel] at this
            rw [this, hnormZ, hnormZ]; ring
          simp_rw [key]
          have : ∀ i, W i * (2 * R^2 - 2 * inner ℝ (Z i - c) (Z j - c))
              = 2 * R^2 * W i - 2 * (W i * inner ℝ (Z i - c) (Z j - c)) := fun i => by ring
          simp_rw [this]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hinner0, hW1]; ring
        have hfnn : ∀ k j, 0 ≤ W k * (1 - ‖Z k - Z j‖^2) := by
          intro k j
          have h1 : ‖Z k - Z j‖ ≤ 1 := by rw [← dist_eq_norm]; exact hdK _ (hZS k).1 _ (hZS j).1
          have h2 := norm_nonneg (Z k - Z j)
          exact mul_nonneg (hWnn k) (by nlinarith)
        have hsumf : ∀ j, ∑ k, W k * (1 - ‖Z k - Z j‖^2) = 1 - 2 * R^2 := by
          intro j
          simp_rw [mul_sub, mul_one]
          rw [Finset.sum_sub_distrib, hW1, hsq2]
        have hWj : ∀ j, W j ≤ 1 - 2 * R^2 := by
          intro j
          have := Finset.single_le_sum (fun k _ => hfnn k j) (Finset.mem_univ j)
          rw [hsumf] at this
          simpa using this
        have hsumW : (1:ℝ) ≤ (n + 1) * (1 - 2 * R^2) := by
          have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hWj j)
          rw [hW1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
          push_cast at this; linarith
        have hrn2 : rn n ^ 2 = (n : ℝ) / (2 * n + 2) := by
          unfold rn; rw [Real.sq_sqrt (by positivity)]
        have hrn0 : 0 ≤ rn n := Real.sqrt_nonneg _
        have hRle : R ≤ rn n := by
          unfold rn
          rw [Real.le_sqrt hR0 (by positivity), le_div_iff₀ (by positivity)]
          nlinarith
        refine ⟨⟨c, fun x hx => Metric.mem_closedBall.mpr ((hcR x hx).trans hRle)⟩, ?_⟩
        intro hno
        have hRge : rn n ≤ R := by
          by_contra hlt
          push_neg at hlt
          exact hno ⟨c, R, hR0, hlt, fun x hx => Metric.mem_closedBall.mpr (hcR x hx)⟩
        have hR2 : (n : ℝ) / (2 * n + 2) ≤ R^2 := by
          rw [← hrn2]; exact pow_le_pow_left₀ hrn0 hRge 2
        have hR2' : (n : ℝ) ≤ R^2 * (2 * n + 2) := by
          rwa [div_le_iff₀ (by positivity)] at hR2
        have hWeq : ∀ j, W j = 1 - 2 * R^2 := by
          have hz : ∑ j, ((1 - 2 * R^2) - W j) = 0 := by
            rw [Finset.sum_sub_distrib, hW1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            nlinarith
          intro j
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
            sub_nonneg.mpr (hWj j))).mp hz j (Finset.mem_univ j)
          linarith
        have hWpos : ∀ j, 0 < W j := by
          intro j
          rcases (hWnn j).lt_or_eq with h | h
          · exact h
          · exfalso
            have : ∀ k, W k = 0 := fun k => by rw [hWeq k, ← hWeq j, h]
            simp [this] at hW1
        refine ⟨Z, ⟨one_pos, fun i j hij => ?_⟩, ?_⟩
        · have hpair := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
            (fun k _ _ => hfnn k j)
          rw [Finset.sum_pair hij, hsumf, sub_self, norm_zero] at hpair
          have hj : W j * (1 - (0:ℝ)^2) = W j := by ring
          rw [hj, ← hWeq j] at hpair
          have hi0 : W i * (1 - ‖Z i - Z j‖^2) = 0 := le_antisymm (by linarith) (hfnn i j)
          have hn : 1 - ‖Z i - Z j‖^2 = 0 := by
            rcases mul_eq_zero.mp hi0 with h | h
            · exact absurd h (hWpos i).ne'
            · exact h
          rw [dist_eq_norm]
          have h2 := norm_nonneg (Z i - Z j)
          have h3 : ‖Z i - Z j‖^2 = (1:ℝ)^2 := by linarith
          exact (pow_left_inj₀ h2 zero_le_one two_ne_zero).mp h3
        · rintro _ ⟨i, rfl⟩; exact (hZS i).1
