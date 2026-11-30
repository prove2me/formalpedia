-- Prove2me | solution 1 for ConeLifts.Factorization.Supplement.polytope_factorization_theorem
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:23.620082+00:00
-- url     : https://prove2.me/submissions/e07c01c5-1cfa-4f18-9aed-2f9de4ea0698

import Mathlib
import Definitions.hex_54.hex_42.Def_ConeLifts_StableSet_HasConeLift
import Definitions.hex_38.hex_bd.Def_ConeLifts_Shared_polar
import Definitions.hex_1c.hex_c7.Def_ConeLifts_StableSet_IsSlackMatrix
import Definitions.hex_2d.hex_88.Def_ConeLifts_StableSet_HasConeFactorization

open ConeLifts

open ConeLifts.StableSet

/-- **Theorem 3.3** of Gouveia, Parrilo & Thomas, arXiv:1111.3164v2, p. 9: "If a full-dimensional
polytope P has a proper K-lift then every slack matrix of P admits a K-factorization. Conversely,
if some slack matrix of P has a K-factorization then P has a K-lift."

`K ⊆ ℝᵐ` is a full-dimensional closed convex cone (Definition 2.1, p. 3). `P ⊆ ℝⁿ` is the convex
hull of a finite set with the origin in its interior (§3, p. 9). The slack matrices of `P` are the
canonical slack matrix `(1 − ⟨p, y⟩)` on `ext(P) × ext(P°)` with positively scaled columns
(`IsSlackMatrix`, Definition 3.1). Recorded repair, first sentence only: `1 ≤ n` (for `n = 0`,
`P = {0}` has a proper `ℝᵐ`-lift while `(ℝᵐ)* = {0}` cannot factor its slack matrix `(1)`). -/
theorem solution {n m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (hK_cone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K)
    (hK_full : (interior K).Nonempty)
    (P : Set (EuclideanSpace ℝ (Fin n)))
    (hP_polytope : ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      P = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))
    (hP_origin : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior P) :
    (1 ≤ n → HasProperConeLift K P →
      ∀ M : Matrix (Set.extremePoints ℝ P) (Set.extremePoints ℝ (ConeLifts.Shared.polar P)) ℝ,
        IsSlackMatrix P M → HasConeFactorization K M) ∧
    ((∃ M : Matrix (Set.extremePoints ℝ P) (Set.extremePoints ℝ (ConeLifts.Shared.polar P)) ℝ,
        IsSlackMatrix P M ∧ HasConeFactorization K M) → HasConeLift K P) := by
          obtain ⟨V0, hV0⟩ := hP_polytope
          have hPconv : Convex ℝ P := hV0 ▸ convex_convexHull ℝ _
          have hPcpt : IsCompact P := hV0 ▸ Set.Finite.isCompact_convexHull ℝ V0.finite_toSet
          have hPclosed : IsClosed P := hPcpt.isClosed
          obtain ⟨R, hRpos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ P, ‖x‖ ≤ R := by
            obtain ⟨R, hR⟩ := hPcpt.isBounded.exists_norm_le
            exact ⟨max R 1, by positivity, fun x hx => (hR x hx).trans (le_max_left _ _)⟩
          have hP0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ P := interior_subset hP_origin
          obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP_origin)
          set Q := ConeLifts.Shared.polar P with hQdef
          have hQ0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Q := fun x _ => by simp
          have hQsmall : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 / R → v ∈ Q := by
            intro v hv x hx
            calc inner ℝ (x) (v) ≤ ‖x‖ * ‖v‖ := real_inner_le_norm _ _
              _ ≤ R * (1 / R) := mul_le_mul (hR x hx) hv (norm_nonneg _) hRpos.le
              _ = 1 := by field_simp
          have hQconv : Convex ℝ Q := by
            intro y1 hy1 y2 hy2 s t hs ht hst x hx
            simp only [inner_add_right, real_inner_smul_right]
            nlinarith [hy1 x hx, hy2 x hx]
          have hQclosed : IsClosed Q := by
            have : Q = ⋂ x ∈ P, {y | inner ℝ (x) (y) ≤ 1} := by
              ext y; simp [hQdef, ConeLifts.Shared.polar]
            rw [this]
            exact isClosed_biInter fun x _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
          have hQbdd : ∀ y ∈ Q, ‖y‖ ≤ 2 / r := by
            intro y hy
            by_cases h0 : y = 0
            · simp [h0]; positivity
            have hny : 0 < ‖y‖ := norm_pos_iff.mpr h0
            have hx : (r / 2 / ‖y‖) • y ∈ P := by
              apply hr
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
              field_simp
              linarith
            have := hy _ hx
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at this
            have h2 : r / 2 / ‖y‖ * ‖y‖ ^ 2 = r / 2 * ‖y‖ := by field_simp
            rw [h2] at this
            rw [le_div_iff₀ hrpos]
            nlinarith
          have hQcpt : IsCompact Q :=
            Metric.isCompact_of_isClosed_isBounded hQclosed (isBounded_iff_forall_norm_le.mpr ⟨2 / r, hQbdd⟩)
          constructor
          · intro hn hlift M hM
            obtain ⟨L, π, hPeq, z0, hz0L, hz0K⟩ := hlift
            obtain ⟨w, hw, hMw⟩ := hM
            have hz0K' : z0 ∈ K := interior_subset hz0K
            open scoped Pointwise in
            have hsmulint : ∀ x ∈ interior K, ∀ c : ℝ, 0 < c → c • x ∈ interior K := by
              intro x hx c hc
              have h1 : c • x ∈ c • interior K := Set.smul_mem_smul_set hx
              rw [← interior_smul₀ hc.ne' K] at h1
              refine interior_mono ?_ h1
              rintro _ ⟨y, hy, rfl⟩
              exact hK_cone c hc.le y hy
            have sep : ∀ ℓ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ, (∀ z ∈ K ∩ (L : Set _), ℓ z ≤ 1) →
                ∃ bb ∈ ConeLifts.Shared.dualCone K, ∃ κ : ℝ, 0 ≤ κ ∧
                  ∀ z ∈ (L : Set _), inner ℝ z bb + κ = 1 - ℓ z := by
              intro ℓ hℓ
              by_cases hconst : ∀ z ∈ (L : Set (EuclideanSpace ℝ (Fin m))), ℓ z = ℓ z0
              · refine ⟨0, ?_, 1 - ℓ z0, ?_, ?_⟩
                · intro x hx; simp
                · linarith [hℓ z0 ⟨hz0K', hz0L⟩]
                · intro z hz; simp [hconst z hz]
              push_neg at hconst
              obtain ⟨z1, hz1L, hz1⟩ := hconst
              set d : EuclideanSpace ℝ (Fin m) := (ℓ z1 - ℓ z0)⁻¹ • (z1 - z0) with hd
              have hdℓ : ℓ d = 1 := by
                rw [hd, map_smul, map_sub, smul_eq_mul]
                field_simp [sub_ne_zero.mpr hz1]
              have hdir : z1 - z0 ∈ L.direction := AffineSubspace.vsub_mem_direction hz1L hz0L
              have hddir : d ∈ L.direction := L.direction.smul_mem _ hdir
              have hLmem : ∀ v ∈ L.direction, v + z0 ∈ (L : Set _) :=
                fun v hv => AffineSubspace.vadd_mem_of_mem_direction hv hz0L
              set T : Set (EuclideanSpace ℝ (Fin m)) := {z | z ∈ (L : Set _) ∧ 1 < ℓ z} with hT
              have hTconv : Convex ℝ T := by
                intro x hx y hy s t hs ht hst
                refine ⟨L.convex hx.1 hy.1 hs ht hst, ?_⟩
                rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                rcases eq_or_lt_of_le hs with hs0 | hs0
                · subst hs0; simp at hst; subst hst; simp; exact hy.2
                · nlinarith [hx.2, hy.2]
              have hdisj : Disjoint (interior K) T := by
                rw [Set.disjoint_left]
                intro z hzK hzT
                have := hℓ z ⟨interior_subset hzK, hzT.1⟩
                linarith [hzT.2]
              obtain ⟨f, u, hfK, hfT⟩ :=
                geometric_hahn_banach_open hK_convex.interior isOpen_interior hTconv hdisj
              set s0 : ℝ := |1 - ℓ z0| + 1 with hs0
              have hs0gt : 1 - ℓ z0 < s0 := by
                have := le_abs_self (1 - ℓ z0); linarith
              have hf0 : ∀ v ∈ L.direction, ℓ v = 0 → f v = 0 := by
                intro v hv hℓv
                by_contra hfv
                set C : ℝ := |s0 * f d + f z0 - u| + 1
                set rr : ℝ := -C / f v
                have hmemT : (rr • v + s0 • d) + z0 ∈ T := by
                  refine ⟨hLmem _ (L.direction.add_mem (L.direction.smul_mem _ hv)
                    (L.direction.smul_mem _ hddir)), ?_⟩
                  rw [map_add, map_add, map_smul, map_smul, hℓv, hdℓ, smul_eq_mul, smul_eq_mul]
                  linarith
                have := hfT _ hmemT
                rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
                have hrr : rr * f v = -C := by
                  simp only [rr]; field_simp
                have hC := le_abs_self (s0 * f d + f z0 - u)
                linarith
              set μ : ℝ := f d with hμdef
              have hfL : ∀ z ∈ (L : Set _), f z = f z0 + μ * (ℓ z - ℓ z0) := by
                intro z hz
                have hv : (z - z0) - (ℓ z - ℓ z0) • d ∈ L.direction :=
                  L.direction.sub_mem (AffineSubspace.vsub_mem_direction hz hz0L)
                    (L.direction.smul_mem _ hddir)
                have hℓv : ℓ ((z - z0) - (ℓ z - ℓ z0) • d) = 0 := by
                  rw [map_sub, map_sub, map_smul, hdℓ, smul_eq_mul]; ring
                have := hf0 _ hv hℓv
                rw [map_sub, map_sub, map_smul, smul_eq_mul] at this
                linarith
              have hfz0 : f z0 < u := hfK z0 hz0K
              have hu0 : 0 ≤ u := by
                by_contra hu
                push_neg at hu
                have hneg : f z0 < 0 := by linarith
                have hc : 0 < u / (2 * f z0) := div_pos_of_neg_of_neg hu (by linarith)
                have := hfK _ (hsmulint z0 hz0K _ hc)
                rw [map_smul, smul_eq_mul] at this
                have h2 : u / (2 * f z0) * f z0 = u / 2 := by
                  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hneg.ne]
                linarith
              have hfint : ∀ x ∈ interior K, f x ≤ 0 := by
                intro x hx
                by_contra hfx
                push_neg at hfx
                have hc : 0 < (|u| + 1) / f x := by positivity
                have := hfK _ (hsmulint x hx _ hc)
                rw [map_smul, smul_eq_mul] at this
                have h2 : (|u| + 1) / f x * f x = |u| + 1 := by field_simp
                have := le_abs_self u
                linarith
              have hfKle : ∀ x ∈ K, f x ≤ 0 := by
                intro x hx
                have hcl : K ⊆ closure (interior K) := by
                  rw [Convex.closure_interior_eq_closure_of_nonempty_interior hK_convex hK_full,
                    hK_closed.closure_eq]
                exact closure_minimal hfint (isClosed_le f.continuous continuous_const) (hcl hx)
              have hTs : ∀ s : ℝ, 1 - ℓ z0 < s → u ≤ f z0 + s * μ := by
                intro s hs
                have hmemT : s • d + z0 ∈ T := by
                  refine ⟨hLmem _ (L.direction.smul_mem _ hddir), ?_⟩
                  rw [map_add, map_smul, hdℓ, smul_eq_mul]
                  linarith
                have := hfT _ hmemT
                rw [map_add, map_smul, smul_eq_mul] at this
                linarith
              have hμ : 0 < μ := by
                have h1 := hTs s0 hs0gt
                have hs0pos : 0 < s0 := by positivity
                by_contra hμ
                push_neg at hμ
                nlinarith
              have hstar : u ≤ f z0 + μ * (1 - ℓ z0) := by
                by_contra hlt
                push_neg at hlt
                set ε : ℝ := (u - f z0 - μ * (1 - ℓ z0)) / (2 * μ)
                have hε : 0 < ε := by
                  apply div_pos <;> linarith
                have h1 := hTs (1 - ℓ z0 + ε) (by linarith)
                have h2 : ε * μ = (u - f z0 - μ * (1 - ℓ z0)) / 2 := by
                  simp only [ε]; field_simp
                nlinarith
              refine ⟨(-(1 / μ)) • (InnerProductSpace.toDual ℝ _).symm f, ?_, 1 - ℓ z0 + f z0 / μ, ?_, ?_⟩
              · intro x hx
                rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
                have := hfKle x hx
                have : 0 ≤ 1 / μ := by positivity
                nlinarith
              · have : 0 ≤ (f z0 + μ * (1 - ℓ z0)) / μ := div_nonneg (by linarith) hμ.le
                have h2 : (f z0 + μ * (1 - ℓ z0)) / μ = 1 - ℓ z0 + f z0 / μ := by
                  field_simp; ring
                linarith
              · intro z hz
                rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, hfL z hz]
                field_simp
                ring
            have hbig : ∀ y ∈ Set.extremePoints ℝ Q, ∀ t : ℝ, 1 < t → t • y ∈ Q → False := by
              intro y hy t ht hty
              have hy0 : (0 : EuclideanSpace ℝ (Fin n)) = y := by
                refine ((mem_extremePoints.mp hy).2 0 hQ0 (t • y) hty ?_).1
                refine ⟨1 - 1 / t, 1 / t, ?_, by positivity, by ring, ?_⟩
                · rw [sub_pos, div_lt_one (by linarith)]; exact ht
                · rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (by positivity), one_smul]
              subst hy0
              set e : EuclideanSpace ℝ (Fin n) := (1 / R) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
              have hne : ‖e‖ = 1 / R := by
                simp only [e, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one]
                exact Real.norm_of_nonneg (by positivity)
              have he : e ∈ Q := hQsmall e hne.le
              have he' : -e ∈ Q := hQsmall (-e) (by rw [norm_neg, hne])
              have := ((mem_extremePoints.mp hy).2 e he (-e) he' ⟨1/2, 1/2, by norm_num, by norm_num,
                by norm_num, by rw [smul_neg, add_neg_cancel]⟩).1
              rw [this, norm_zero] at hne
              have : 0 < 1 / R := by positivity
              linarith
            have hb : ∀ y : Set.extremePoints ℝ Q, ∃ bb ∈ ConeLifts.Shared.dualCone K,
                ∀ z ∈ (L : Set _), inner ℝ z bb = 1 - inner ℝ (π z) (y : EuclideanSpace ℝ (Fin n)) := by
              intro y
              let ℓ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
                { toFun := fun z => inner ℝ (π z) (y : EuclideanSpace ℝ (Fin n))
                  map_add' := fun z1 z2 => by simp [inner_add_left]
                  map_smul' := fun c z => by simp [real_inner_smul_left] }
              have hyQ : (y : EuclideanSpace ℝ (Fin n)) ∈ Q := extremePoints_subset y.2
              have hℓ : ∀ z ∈ K ∩ (L : Set _), ℓ z ≤ 1 := by
                intro z hz
                have : π z ∈ P := by rw [hPeq]; exact ⟨z, hz, rfl⟩
                exact hyQ _ this
              obtain ⟨bb, hbb, κ, hκ, hbeq⟩ := sep ℓ hℓ
              refine ⟨bb, hbb, ?_⟩
              have hκ0 : κ = 0 := by
                by_contra hκne
                have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκne)
                apply hbig y y.2 (1 + κ) (by linarith)
                intro x hx
                rw [hPeq] at hx
                obtain ⟨z, hz, rfl⟩ := hx
                have h1 := hbeq z hz.2
                have h2 := hbb z hz.1
                have h3 : inner ℝ (π z) (y : EuclideanSpace ℝ (Fin n)) ≤ 1 - κ := by
                  change inner ℝ z bb + κ = 1 - inner ℝ (π z) (y : EuclideanSpace ℝ (Fin n)) at h1
                  linarith
                rw [real_inner_smul_right]
                nlinarith
              intro z hz
              have h1 := hbeq z hz
              rw [hκ0, add_zero] at h1
              exact h1
            have ha : ∀ p : Set.extremePoints ℝ P, ∃ z ∈ K ∩ (L : Set _), π z = p := by
              intro p
              exact hPeq.subset (extremePoints_subset p.2)
            choose bb hbK hbeq using hb
            choose a haKL hap using ha
            refine ⟨a, fun y => w y • bb y, fun i => (haKL i).1, ?_, ?_⟩
            · intro y x hx
              rw [real_inner_smul_right]
              exact mul_nonneg (hw y).le (hbK y x hx)
            · intro i j
              rw [hMw, real_inner_smul_right, hbeq j _ (haKL i).2, hap i]
              rfl
          · rintro ⟨M, ⟨w, hw, hMw⟩, a, b, haK, hbK, hab⟩
            -- every point of Q is below 1 against x when all extreme points are
            have hF1 : ∀ x : EuclideanSpace ℝ (Fin n),
                (∀ y ∈ Set.extremePoints ℝ Q, inner ℝ x y ≤ 1) → x ∈ P := by
              intro x hx
              have hxQ : ∀ y ∈ Q, inner ℝ x y ≤ 1 := by
                have hsub : Q ⊆ {y | inner ℝ x y ≤ 1} := by
                  rw [← closure_convexHull_extremePoints hQcpt hQconv]
                  apply closure_minimal
                  · apply convexHull_min hx
                    exact convex_halfSpace_le
                      ⟨fun _ _ => inner_add_right _ _ _, fun _ _ => real_inner_smul_right _ _ _⟩ 1
                  · exact isClosed_le (continuous_const.inner continuous_id) continuous_const
                exact fun y hy => hsub hy
              by_contra hxP
              obtain ⟨f, u, hfP, hfx⟩ := geometric_hahn_banach_closed_point hPconv hPclosed hxP
              have hu : 0 < u := by have := hfP 0 hP0; simpa using this
              set y : EuclideanSpace ℝ (Fin n) := (1 / u) • (InnerProductSpace.toDual ℝ _).symm f
              have hyx : ∀ z, inner ℝ z y = f z / u := by
                intro z
                rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
                ring
              have hyQ : y ∈ Q := by
                intro z hz
                rw [hyx, div_le_one hu]
                exact (hfP z hz).le
              have := hxQ y hyQ
              rw [hyx, div_le_one hu] at this
              linarith
            -- Q lies in the affine span of its extreme points
            have hQaff : Q ⊆ (affineSpan ℝ (Set.extremePoints ℝ Q) : Set _) := by
              intro y hy
              rw [← closure_convexHull_extremePoints hQcpt hQconv] at hy
              exact closure_minimal (convexHull_subset_affineSpan _)
                (AffineSubspace.closed_of_finiteDimensional _) hy
            have hspan : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ vectorSpan ℝ (Set.extremePoints ℝ Q) := by
              intro v
              set c : ℝ := 1 / (R * (‖v‖ + 1)) with hc
              have hcpos : 0 < c := by positivity
              have hcv : c • v ∈ Q := by
                apply hQsmall
                rw [norm_smul, Real.norm_of_nonneg hcpos.le, hc]
                rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hRpos]
                nlinarith [norm_nonneg v]
              have hmem := AffineSubspace.vsub_mem_direction (hQaff hcv) (hQaff hQ0)
              rw [direction_affineSpan, vsub_eq_sub, sub_zero] at hmem
              have := Submodule.smul_mem _ c⁻¹ hmem
              rwa [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul] at this
            let Rel : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → Prop := fun z x =>
              ∀ y : Set.extremePoints ℝ Q, inner ℝ z (b y) = w y * (1 - inner ℝ x (y : EuclideanSpace ℝ (Fin n)))
            let G : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
              { carrier := {v | ∃ φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ, ∀ z x, Rel z x → φ z = inner ℝ v x}
                add_mem' := by
                  rintro v1 v2 ⟨φ1, h1⟩ ⟨φ2, h2⟩
                  exact ⟨φ1 + φ2, fun z x h => by simp [h1 z x h, h2 z x h, inner_add_left]⟩
                zero_mem' := ⟨0, fun z x h => by simp⟩
                smul_mem' := by
                  rintro c v ⟨φ, h⟩
                  exact ⟨c • φ, fun z x h' => by simp [h z x h', real_inner_smul_left]⟩ }
            have hgood : ∀ v : EuclideanSpace ℝ (Fin n),
                ∃ φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ, ∀ z x, Rel z x → φ z = inner ℝ v x := by
              intro v
              have hle : vectorSpan ℝ (Set.extremePoints ℝ Q) ≤ G := by
                rw [vectorSpan_def, Submodule.span_le]
                rintro _ ⟨y1, hy1, y2, hy2, rfl⟩
                refine ⟨(1 / w ⟨y2, hy2⟩) • (innerSL ℝ (b ⟨y2, hy2⟩)).toLinearMap
                  - (1 / w ⟨y1, hy1⟩) • (innerSL ℝ (b ⟨y1, hy1⟩)).toLinearMap, ?_⟩
                intro z x h
                have e1 : inner ℝ z (b ⟨y1, hy1⟩) = w ⟨y1, hy1⟩ * (1 - inner ℝ y1 x) := by
                  rw [h ⟨y1, hy1⟩, real_inner_comm]
                have e2 : inner ℝ z (b ⟨y2, hy2⟩) = w ⟨y2, hy2⟩ * (1 - inner ℝ y2 x) := by
                  rw [h ⟨y2, hy2⟩, real_inner_comm]
                have w1 := hw ⟨y1, hy1⟩
                have w2 := hw ⟨y2, hy2⟩
                simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
                  innerSL_apply_apply, smul_eq_mul, vsub_eq_sub, inner_sub_left]
                rw [real_inner_comm z (b ⟨y2, hy2⟩), real_inner_comm z (b ⟨y1, hy1⟩), e1, e2]
                field_simp
                ring
              exact hle (hspan v)
            choose φ hφ using hgood
            let π : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
              ∑ k : Fin n, (φ (EuclideanSpace.basisFun (Fin n) ℝ k)).smulRight
                (EuclideanSpace.basisFun (Fin n) ℝ k)
            have hπ : ∀ z x, Rel z x → π z = x := by
              intro z x h
              simp only [π, LinearMap.sum_apply, LinearMap.smulRight_apply]
              simp only [hφ _ z x h]
              exact OrthonormalBasis.sum_repr' _ x
            let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)) :=
              { carrier := {z | Rel z (π z)}
                smul_vsub_vadd_mem' := by
                  intro c p1 p2 p3 h1 h2 h3 y
                  simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, inner_add_left,
                    real_inner_smul_left, inner_sub_left]
                  rw [h1 y, h2 y, h3 y]
                  ring }
            refine ⟨L, π, ?_⟩
            apply Set.Subset.antisymm
            · have hext : Set.extremePoints ℝ P ⊆ V0 := by
                have := extremePoints_convexHull_subset (𝕜 := ℝ) (A := (V0 : Set (EuclideanSpace ℝ (Fin n))))
                rwa [← hV0] at this
              have hPhull : P = convexHull ℝ (Set.extremePoints ℝ P) := by
                have hcl : IsClosed (convexHull ℝ (Set.extremePoints ℝ P)) :=
                  (Set.Finite.isCompact_convexHull ℝ (V0.finite_toSet.subset hext)).isClosed
                rw [← hcl.closure_eq, closure_convexHull_extremePoints hPcpt hPconv]
              intro x hx
              rw [hPhull] at hx
              refine convexHull_min ?_ ((hK_convex.inter L.convex).linear_image π) hx
              intro p hp
              have hrel : Rel (a ⟨p, hp⟩) p := by
                intro y
                rw [hab, hMw]
                rfl
              refine ⟨a ⟨p, hp⟩, ⟨haK _, ?_⟩, hπ _ _ hrel⟩
              show Rel (a ⟨p, hp⟩) (π (a ⟨p, hp⟩))
              rw [hπ _ _ hrel]
              exact hrel
            · rintro _ ⟨z, ⟨hzK, hzL⟩, rfl⟩
              apply hF1
              intro y hy
              have h1 : Rel z (π z) := hzL
              have e := h1 ⟨y, hy⟩
              have h0 := hbK ⟨y, hy⟩ z hzK
              have hwy := hw ⟨y, hy⟩
              rw [e] at h0
              have : 0 ≤ 1 - inner ℝ (π z) y := (mul_nonneg_iff_of_pos_left hwy).mp h0
              linarith
