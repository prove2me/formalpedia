-- Prove2me | solution 1 for SemialgebraicSDP.Copositive.Supplement.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:04:45.312522+00:00
-- url     : https://prove2.me/submissions/ac13f9fe-2f21-4016-9609-c7a51e068cd5

import Mathlib
import Definitions.hex_87.hex_52.Def_SemialgebraicSDP_Copositive_Supplement_HilbertCones

open SemialgebraicSDP
open SemialgebraicSDP.Copositive
open SemialgebraicSDP.Copositive.Supplement
set_option maxHeartbeats 0

/-- Hilbert's classification (Theorem 3.2), with the missing boundary cases restored.
The degree is 2d, as required by the degree-d summands in the source definition. -/
theorem solution (n d : ℕ) :
    sosForms n d ⊆ nonnegativeForms n (2 * d) ∧
    (sosForms n d = nonnegativeForms n (2 * d) ↔
      n ≤ 2 ∨ d ≤ 1 ∨ (n = 3 ∧ d = 2)) := by
        have hincl : ∀ (n d : ℕ), sosForms n d ⊆ nonnegativeForms n (2 * d) := by
          rintro n d p ⟨k, h, hh, rfl⟩
          refine ⟨?_, ?_⟩
          · apply MvPolynomial.IsHomogeneous.sum
            intro i _
            have := (hh i).pow 2
            rwa [mul_comm] at this
          · intro x
            rw [map_sum]
            apply Finset.sum_nonneg
            intro i _
            rw [map_pow]
            positivity

        have hlist : ∀ (n d : ℕ) (l : List (MvPolynomial (Fin n) ℝ)),
            (∀ q ∈ l, q.IsHomogeneous d) → (l.map (fun q => q ^ 2)).sum ∈ sosForms n d := by
          clear hincl
          intro n d l hl
          refine ⟨l.length, fun i => l[i], fun i => hl _ (by simp), ?_⟩
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp

        have heuler : ∀ (n m : ℕ) (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous (m+1) → ∀ x : Fin n → ℝ,
            ((m:ℝ)+1) * MvPolynomial.eval x p = ∑ i, x i * MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
          clear hincl hlist
          intro n m p hp x
          have := congrArg (MvPolynomial.eval x) hp.sum_X_mul_pderiv
          rw [map_sum] at this
          simp at this
          linarith

        have hpd : ∀ (n m : ℕ) (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous (m+1) → ∀ i : Fin n,
            (MvPolynomial.pderiv i p).IsHomogeneous m := by
          clear hincl hlist heuler
          intro n m p hp i
          simpa using hp.pderiv (i := i)

        have hzero : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous 0 → ∃ c, p = MvPolynomial.C c := by
          clear hincl hlist heuler hpd
          intro n p hp
          exact ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by simpa using hp.totalDegree_le)⟩

        have hlin : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous 1 →
            ∃ a : Fin n → ℝ, ∀ x, MvPolynomial.eval x p = ∑ i, a i * x i := by
          clear hincl hlist
          intro n p hp
          choose a ha using fun i => hzero n _ (hpd n 0 p hp i)
          refine ⟨a, fun x => ?_⟩
          have := heuler n 0 p hp x
          simp [ha] at this
          rw [this]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _

        have hquad : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous 2 →
            ∃ a : Fin n → Fin n → ℝ, ∀ x, MvPolynomial.eval x p = ∑ i, ∑ j, a i j * x i * x j := by
          clear hincl hlist hzero
          intro n p hp
          choose a ha using fun i => hlin n _ (hpd n 1 p hp i)
          refine ⟨fun i j => a i j / 2, fun x => ?_⟩
          have := heuler n 1 p hp x
          simp [ha] at this
          have h2 : MvPolynomial.eval x p = (∑ i, x i * ∑ j, a i j * x j) / 2 := by rw [← this]; ring
          rw [h2, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          ring

        have hd0 : ∀ (n : ℕ) , nonnegativeForms n (2 * 0) ⊆ sosForms n 0 := by
          clear hincl hlist heuler hpd hlin hquad
          rintro n p ⟨hp, hp2⟩
          obtain ⟨c, rfl⟩ := hzero n p hp
          have hc : 0 ≤ c := by simpa using hp2 0
          refine ⟨1, fun _ => MvPolynomial.C (√c), fun _ => MvPolynomial.isHomogeneous_C _ _, ?_⟩
          simp [← map_pow, Real.sq_sqrt hc]

        have hd1 : ∀ (n : ℕ) , nonnegativeForms n (2 * 1) ⊆ sosForms n 1 := by
          clear hincl hlist heuler hpd hzero hlin hd0
          rintro n p ⟨hp, hp2⟩
          obtain ⟨a, ha⟩ := hquad n p hp
          let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (a i j + a j i) / 2
          have hA2 : ∀ x : Fin n → ℝ, MvPolynomial.eval x p = ∑ i, ∑ j, A i j * x i * x j := by
            intro x
            have h1 : ∑ i, ∑ j, a i j * x i * x j = ∑ i, ∑ j, a j i * x i * x j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            have h2 : ∑ i, ∑ j, A i j * x i * x j = (∑ i, ∑ j, a i j * x i * x j + ∑ i, ∑ j, a j i * x i * x j)/2 := by
              rw [← Finset.sum_add_distrib, Finset.sum_div]
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.sum_add_distrib, Finset.sum_div]
              apply Finset.sum_congr rfl
              intro j _
              simp only [A, Matrix.of_apply]
              ring
            rw [h2, ← h1, ha]
            ring
          have hA : A.PosSemidef := by
            refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
            · ext i j
              simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
              ring
            · intro x
              have := hp2 x
              rw [hA2] at this
              have e : star x ⬝ᵥ (A.mulVec x) = ∑ i, ∑ j, A i j * x i * x j := by
                simp only [dotProduct, Matrix.mulVec]
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                simp only [Pi.star_apply, star_trivial]
                ring
              rw [e]
              exact this
          obtain ⟨m, v, hB⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hA
          refine ⟨m, fun k => ∑ i, MvPolynomial.C (v k i) * MvPolynomial.X i, ?_, ?_⟩
          · intro k
            apply MvPolynomial.IsHomogeneous.sum
            intro i _
            simpa using (MvPolynomial.isHomogeneous_C (Fin n) (v k i)).mul (MvPolynomial.isHomogeneous_X ℝ i)
          · apply MvPolynomial.funext
            intro x
            rw [hA2, hB]
            simp only [map_sum, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.sum_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, star_trivial, sq, Finset.sum_mul_sum, Finset.sum_mul]
            simp only [Finset.mul_sum]
            rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring

        have hn0 : ∀ (d : ℕ) , nonnegativeForms 0 (2 * d) ⊆ sosForms 0 d := by
          clear hincl hlist heuler hpd hzero hlin hquad hd1
          rintro d p ⟨hp, hp2⟩
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · exact hd0 0 ⟨hp, hp2⟩
          · have : p = 0 := by
              obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (R := ℝ) (Fin 0) p
              by_contra h
              have h1 := hp.totalDegree h
              rw [MvPolynomial.totalDegree_C] at h1
              omega
            subst this
            exact ⟨0, fun _ => 0, fun i => i.elim0, by simp⟩

        have heval : ∀ (n m : ℕ) (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous m → ∀ (r : ℝ) (x : Fin n → ℝ),
            MvPolynomial.eval (fun i => r * x i) p = r ^ m * MvPolynomial.eval x p := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0
          intro n m p hp r x
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s hs
          have h1 := hp (MvPolynomial.mem_support_iff.1 hs)
          replace h1 : s.degree = m := by rw [Finsupp.degree_eq_weight_one]; exact h1
          rw [Finsupp.degree_eq_sum] at h1
          simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          rw [h1]
          ring

        have hn1 : ∀ (d : ℕ) , nonnegativeForms 1 (2 * d) ⊆ sosForms 1 d := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0
          rintro d p ⟨hp, hp2⟩
          have hc := hp2 (fun _ => 1)
          set c := MvPolynomial.eval (fun _ => 1) p with hcd
          refine ⟨1, fun _ => MvPolynomial.C (√c) * MvPolynomial.X 0 ^ d, fun _ => ?_, ?_⟩
          · simpa using (MvPolynomial.isHomogeneous_C (Fin 1) (√c)).mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 1) d)
          · apply MvPolynomial.funext
            intro x
            have h1 := heval 1 (2*d) p hp (x 0) (fun _ => 1)
            have h2 : (fun i : Fin 1 => x 0 * 1) = x := by
              ext i
              rw [Subsingleton.elim i 0]; simp
            rw [h2, ← hcd] at h1
            rw [h1]
            simp [mul_pow, Real.sq_sqrt hc]
            ring

        have huni : ∀ (d : ℕ) (P : Polynomial ℝ), P.natDegree ≤ 2 * d → (∀ t, 0 ≤ P.eval t) →
            ∃ l : List (Polynomial ℝ), (∀ q ∈ l, q.natDegree ≤ d) ∧ P = (l.map (fun q => q ^ 2)).sum := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1
          intro d
          induction d with
          | zero =>
            intro P hP hnn
            obtain ⟨c, rfl⟩ : ∃ c, P = Polynomial.C c := ⟨_, Polynomial.eq_C_of_natDegree_le_zero (by omega)⟩
            have hc : 0 ≤ c := by simpa using hnn 0
            refine ⟨[Polynomial.C (√c)], by simp, ?_⟩
            simp [← map_pow, Real.sq_sqrt hc]
          | succ d ih =>
            intro P hP hnn
            obtain ⟨r, hr⟩ := P.exists_forall_norm_le
            have hmin : ∀ y, P.eval r ≤ P.eval y := by
              intro y
              have := hr y
              rwa [Real.norm_of_nonneg (hnn _), Real.norm_of_nonneg (hnn _)] at this
            have hc := hnn r
            set c := P.eval r with hcdef
            have hroot : (P - Polynomial.C c).IsRoot r := by simp [Polynomial.IsRoot, hcdef]
            obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 hroot
            -- Q r = 0
            have hQev : ∀ y, P.eval y - c = (y - r) * Q.eval y := by
              intro y
              have := congrArg (Polynomial.eval y) hQ
              simpa using this
            have hQr : Q.IsRoot r := by
              have hder : Polynomial.eval r (Polynomial.derivative P) = 0 := by
                have hl : IsLocalMin (fun y => P.eval y) r := Filter.Eventually.of_forall hmin
                have := hl.hasDerivAt_eq_zero (P.hasDerivAt r)
                exact this
              have := congrArg (fun p => Polynomial.eval r (Polynomial.derivative p)) hQ
              simp [Polynomial.derivative_mul] at this
              rw [hder] at this
              exact this.symm
            obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.2 hQr
            have hPR : P - Polynomial.C c = (Polynomial.X - Polynomial.C r) ^ 2 * R := by
              rw [hQ, hR]; ring
            have hRev : ∀ y, P.eval y - c = (y - r)^2 * R.eval y := by
              intro y
              have := congrArg (Polynomial.eval y) hPR
              simpa using this
            have hRnn : ∀ y, 0 ≤ R.eval y := by
              have hcl : IsClosed {y | 0 ≤ R.eval y} := isClosed_le continuous_const R.continuous
              have hd : Dense ({r}ᶜ : Set ℝ) := dense_compl_singleton r
              have hsub : ({r}ᶜ : Set ℝ) ⊆ {y | 0 ≤ R.eval y} := by
                intro y hy
                have hy' : 0 < (y - r)^2 := by
                  have : y - r ≠ 0 := sub_ne_zero.2 hy
                  positivity
                have h1 := hRev y
                have h2 := hmin y
                have h3 : 0 ≤ (y-r)^2 * R.eval y := by linarith
                exact nonneg_of_mul_nonneg_right h3 hy'
              intro y
              have := (hd.mono hsub).closure_eq
              rw [hcl.closure_eq] at this
              have h : y ∈ {y | 0 ≤ R.eval y} := by rw [this]; trivial
              exact h
            have hRdeg : R.natDegree ≤ 2 * d := by
              by_cases hR0 : R = 0
              · simp [hR0]
              · have h1 : ((Polynomial.X - Polynomial.C r) ^ 2 * R).natDegree = 2 + R.natDegree := by
                  rw [Polynomial.Monic.natDegree_mul' ((Polynomial.monic_X_sub_C r).pow 2) hR0]
                  simp
                have h2 : (P - Polynomial.C c).natDegree ≤ 2 * (d+1) := by
                  rw [Polynomial.natDegree_sub_C]; exact hP
                rw [hPR, h1] at h2
                omega
            obtain ⟨l, hl, hRl⟩ := ih R hRdeg hRnn
            refine ⟨Polynomial.C (√c) :: l.map (fun q => (Polynomial.X - Polynomial.C r) * q), ?_, ?_⟩
            · intro q hq
              simp only [List.mem_cons, List.mem_map] at hq
              rcases hq with rfl | ⟨q', hq', rfl⟩
              · simp
              · refine Polynomial.natDegree_mul_le.trans ?_
                have := hl q' hq'
                simp
                omega
            · have hP' : P = Polynomial.C c + (Polynomial.X - Polynomial.C r) ^ 2 * R := by rw [← hPR]; ring
              rw [hP', hRl]
              simp only [List.map_cons, List.sum_cons, List.map_map]
              rw [← map_pow, Real.sq_sqrt hc]
              congr 1
              rw [← List.sum_map_mul_left]
              congr 1
              apply List.map_congr_left
              intro q _
              simp [mul_pow]

        have hn2 : ∀ (d : ℕ) , nonnegativeForms 2 (2 * d) ⊆ sosForms 2 d := by
          clear hincl heuler hpd hzero hlin hquad hd0 hd1 hn0 hn1
          rintro d p ⟨hp, hp2⟩
          let P : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 1] p
          have hPev : ∀ t, P.eval t = MvPolynomial.eval ![t, 1] p := by
            intro t
            simp only [P]
            rw [MvPolynomial.aeval_def, Polynomial.algebraMap_eq, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂,
              MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
            congr 1
            · ext; simp
            · ext i; fin_cases i <;> simp
          have hPdeg : P.natDegree ≤ 2 * d := by
            simp only [P]
            rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
            apply Polynomial.natDegree_sum_le_of_forall_le
            intro s hs
            have h1 := hp (MvPolynomial.mem_support_iff.1 hs)
            replace h1 : s.degree = 2*d := by rw [Finsupp.degree_eq_weight_one]; exact h1
            rw [Finsupp.degree_eq_sum] at h1
            simp [Fin.sum_univ_two] at h1
            simp [Fin.prod_univ_two]
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            rw [Polynomial.natDegree_X_pow]
            omega
          obtain ⟨l, hl, hPl⟩ := huni d P hPdeg (fun t => by rw [hPev]; exact hp2 _)
          let hom : Polynomial ℝ → MvPolynomial (Fin 2) ℝ := fun q =>
            ∑ k ∈ Finset.range (d+1), MvPolynomial.C (q.coeff k) * (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (d-k))
          have hhom : ∀ q, (hom q).IsHomogeneous d := by
            intro q
            apply MvPolynomial.IsHomogeneous.sum
            intro k hk
            have hk' : 0 + (k + (d - k)) = d := by
              have := Finset.mem_range.1 hk
              omega
            have := (MvPolynomial.isHomogeneous_C (Fin 2) (q.coeff k)).mul
              ((MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) k).mul
              (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) (d-k)))
            rwa [hk'] at this
          have hhomev : ∀ q : Polynomial ℝ, q.natDegree ≤ d → ∀ x : Fin 2 → ℝ, x 1 ≠ 0 →
              MvPolynomial.eval x (hom q) = x 1 ^ d * q.eval (x 0 / x 1) := by
            intro q hq x hx
            rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
            simp only [hom, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
            apply Finset.sum_congr rfl
            intro k hk
            have hk' : d = k + (d - k) := by
              have := Finset.mem_range.1 hk
              omega
            have h1 : x 1 ^ d = x 1 ^ k * x 1 ^ (d-k) := by rw [← pow_add, ← hk']
            rw [h1, div_pow]
            field_simp
          have key : p = ((l.map hom).map (fun q => q ^ 2)).sum := by
            have hX : MvPolynomial.X (1 : Fin 2) * (p - ((l.map hom).map (fun q => q ^ 2)).sum) = (0 : MvPolynomial (Fin 2) ℝ) := by
              apply MvPolynomial.funext
              intro x
              simp only [map_mul, MvPolynomial.eval_X, map_sub, map_zero]
              by_cases hx : x 1 = 0
              · simp [hx]
              · have h1 := heval 2 (2*d) p hp (x 1) ![x 0 / x 1, 1]
                have h2 : (fun i : Fin 2 => x 1 * ![x 0 / x 1, 1] i) = x := by
                  ext i
                  fin_cases i
                  · simp; field_simp
                  · simp
                rw [h2, ← hPev, hPl] at h1
                rw [h1, ← Polynomial.coe_evalRingHom, map_list_sum, map_list_sum, ← List.sum_map_mul_left, List.map_map, List.map_map, List.map_map]
                rw [List.map_congr_left (g := ((MvPolynomial.eval x) ∘ (fun q => q ^ 2)) ∘ hom), sub_self, mul_zero]
                intro q hq
                simp only [Function.comp, map_pow, Polynomial.coe_evalRingHom]
                rw [hhomev q (hl q hq) x hx]
                ring
            have := (mul_eq_zero.1 hX).resolve_left (MvPolynomial.X_ne_zero _)
            exact sub_eq_zero.1 this
          rw [key]
          apply hlist
          intro q hq
          obtain ⟨q', _, rfl⟩ := List.mem_map.1 hq
          exact hhom q'

        have hyz0 : ∀ y z : ℝ, 0 = y^2 + z^2 → y = 0 ∧ z = 0 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2
          intro y z h
          constructor
          · nlinarith [sq_nonneg y, sq_nonneg z]
          · nlinarith [sq_nonneg y, sq_nonneg z]

        have hsq0 : ∀ m : ℝ, 0 ≤ -m^2 → m = 0 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0
          intro m h
          nlinarith [sq_nonneg m]

        have hcpos : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ t, 0 < t → 0 ≤ ψ t) → 0 ≤ ψ 0 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0
          intro ψ hc h
          have hcl : IsClosed {y | 0 ≤ ψ y} := isClosed_le continuous_const hc
          have hsub : Set.Ioi (0:ℝ) ⊆ {y | 0 ≤ ψ y} := fun y hy => h y hy
          have := hcl.closure_subset_iff.2 hsub
          rw [closure_Ioi] at this
          exact this Set.self_mem_Ici

        have hlin1 : ∀ a b c d : ℝ, (∀ t : ℝ, 0 ≤ a * t + b * t^2 + c * t^3 + d * t^4) → a = 0 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0
          intro a b c d h
          apply le_antisymm
          · have := hcpos (fun t => -a + b * t - c * t^2 + d * t^3) (by fun_prop) (by
              intro t ht
              have h1 := h (-t)
              have : 0 ≤ t * (-a + b * t - c * t^2 + d * t^3) := by nlinarith
              exact nonneg_of_mul_nonneg_right this ht)
            simp at this
            linarith
          · have := hcpos (fun t => a + b * t + c * t^2 + d * t^3) (by fun_prop) (by
              intro t ht
              have h1 := h t
              have : 0 ≤ t * (a + b * t + c * t^2 + d * t^3) := by nlinarith
              exact nonneg_of_mul_nonneg_right this ht)
            simpa using this

        have hqx : ∀ f g h : ℝ, (∀ x : ℝ, 0 ≤ x^2 * f + 2 * x * g + h) → 0 ≤ f ∧ 0 ≤ f * h - g^2 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hlin1
          intro f g h H
          constructor
          · have := hcpos (fun t => f + 2 * t * g + t^2 * h) (by fun_prop) (by
              intro t ht
              have h1 := H (1/t)
              have : f + 2 * t * g + t^2 * h = t^2 * ((1/t)^2 * f + 2 * (1/t) * g + h) := by field_simp
              rw [this]
              positivity)
            simpa using this
          · have := discrim_le_zero (a := f) (b := 2 * g) (c := h) (by intro x; have := H x; nlinarith)
            unfold discrim at this
            nlinarith

        have hb2 : ∀ a b c : ℝ, (∀ y z : ℝ, 0 ≤ a * y^2 + 2 * b * y * z + c * z^2) →
            ∃ p q r : ℝ, ∀ y z : ℝ, a * y^2 + 2 * b * y * z + c * z^2 = (p * y + q * z)^2 + (r * z)^2 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1
          intro a b c h
          obtain ⟨ha, hD⟩ := hqx a b c (by intro x; have := h x 1; nlinarith)
          have hc : 0 ≤ c := by simpa using h 0 1
          rcases ha.eq_or_lt with h0 | hpos
          · have hb : b = 0 := by
              rw [← h0] at hD
              nlinarith
            refine ⟨0, 0, √c, fun y z => ?_⟩
            rw [mul_pow, Real.sq_sqrt hc, hb, ← h0]
            ring
          · refine ⟨√a, b / √a, √((a * c - b^2) / a), fun y z => ?_⟩
            have hs : 0 < √a := Real.sqrt_pos.2 hpos
            have h1 : √a * (b / √a) = b := by field_simp
            have h2 : (b / √a)^2 = b^2 / a := by rw [div_pow, Real.sq_sqrt ha]
            have h3 : (√a)^2 = a := Real.sq_sqrt ha
            have h4 : (√((a * c - b^2) / a))^2 = (a * c - b^2) / a := Real.sq_sqrt (by positivity)
            have h5 : (a * c - b^2) / a = c - b^2 / a := by field_simp
            rw [h5] at h4
            rw [h5]
            linear_combination (-y^2) * h3 - 2 * y * z * h1 - z^2 * h2 - z^2 * h4

        have hmin2 : ∀ g : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) {p : ℝ × ℝ | p.1^2 + p.2^2 = 1} →
            ∃ b c : ℝ, b^2 + c^2 = 1 ∧ ∀ y z : ℝ, y^2 + z^2 = 1 → g b c ≤ g y z := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2
          intro g hg
          have hK : IsCompact {p : ℝ × ℝ | p.1^2 + p.2^2 = 1} := by
            refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1:ℝ), (-1:ℝ))) (b := ((1:ℝ), (1:ℝ)))) ?_ ?_
            · exact isClosed_eq (by fun_prop) continuous_const
            · rintro ⟨y, z⟩ h
              simp only [Set.mem_ofPred_eq] at h
              refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> nlinarith [sq_nonneg y, sq_nonneg z]
          obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨((1:ℝ), (0:ℝ)), by simp⟩ hg
          exact ⟨p.1, p.2, hp, fun y z h => hmin (show (y, z) ∈ {p : ℝ × ℝ | p.1^2 + p.2^2 = 1} from h)⟩

        have hmin3 : ∀ g : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) →
            ∃ a b c : ℝ, a^2 + b^2 + c^2 = 1 ∧ ∀ x y z : ℝ, x^2 + y^2 + z^2 = 1 → g a b c ≤ g x y z := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2
          intro g hg
          have hK : IsCompact {p : ℝ × ℝ × ℝ | p.1^2 + p.2.1^2 + p.2.2^2 = 1} := by
            refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1:ℝ), (-1:ℝ), (-1:ℝ))) (b := ((1:ℝ), (1:ℝ), (1:ℝ)))) ?_ ?_
            · exact isClosed_eq (by fun_prop) continuous_const
            · rintro ⟨x, y, z⟩ h
              simp only [Set.mem_ofPred_eq] at h
              refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp only <;> nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg x]
          obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨((1:ℝ), (0:ℝ), (0:ℝ)), by simp⟩ hg.continuousOn
          exact ⟨p.1, p.2.1, p.2.2, hp, fun x y z h => hmin (show (x, y, z) ∈ {p : ℝ × ℝ × ℝ | p.1^2 + p.2.1^2 + p.2.2^2 = 1} from h)⟩

        have hext2 : ∀ (n : ℕ) (φ : ℝ → ℝ → ℝ), (∀ r y z : ℝ, φ (r * y) (r * z) = (r^2)^(n+1) * φ y z) →
            (∀ y z : ℝ, y^2 + z^2 = 1 → 0 ≤ φ y z) → ∀ y z : ℝ, 0 ≤ φ y z := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3
          intro n φ hh h y z
          have h0 : 0 ≤ y^2 + z^2 := by positivity
          rcases h0.eq_or_lt with h1 | h1
          · have hy : y = 0 := (hyz0 y z h1).1
            have hz : z = 0 := (hyz0 y z h1).2
            have := hh 0 0 0
            simp at this
            rw [hy, hz, this]
          · have hs : 0 < √(y^2 + z^2) := Real.sqrt_pos.2 h1
            have h2 : (√(y^2 + z^2))^2 = y^2 + z^2 := Real.sq_sqrt h0
            have h3 := hh (√(y^2 + z^2)) (y / √(y^2 + z^2)) (z / √(y^2 + z^2))
            have e1 : √(y^2 + z^2) * (y / √(y^2 + z^2)) = y := by field_simp
            have e2 : √(y^2 + z^2) * (z / √(y^2 + z^2)) = z := by field_simp
            rw [e1, e2] at h3
            rw [h3]
            have := h (y / √(y^2 + z^2)) (z / √(y^2 + z^2)) (by rw [div_pow, div_pow, h2]; field_simp)
            positivity

        have hext3 : ∀ (n : ℕ) (φ : ℝ → ℝ → ℝ → ℝ), (∀ r x y z : ℝ, φ (r * x) (r * y) (r * z) = (r^2)^(n+1) * φ x y z) →
            (∀ x y z : ℝ, x^2 + y^2 + z^2 = 1 → 0 ≤ φ x y z) → ∀ x y z : ℝ, 0 ≤ φ x y z := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2
          intro n φ hh h x y z
          have h0 : 0 ≤ x^2 + y^2 + z^2 := by positivity
          rcases h0.eq_or_lt with h1 | h1
          · have hx : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg x]
            have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg x]
            have hz : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg x]
            have := hh 0 0 0 0
            simp at this
            rw [hx, hy, hz, this]
          · have hs : 0 < √(x^2 + y^2 + z^2) := Real.sqrt_pos.2 h1
            have h2 : (√(x^2 + y^2 + z^2))^2 = x^2 + y^2 + z^2 := Real.sq_sqrt h0
            set s := √(x^2 + y^2 + z^2)
            have h3 := hh s (x / s) (y / s) (z / s)
            have e0 : s * (x / s) = x := by field_simp
            have e1 : s * (y / s) = y := by field_simp
            have e2 : s * (z / s) = z := by field_simp
            rw [e0, e1, e2] at h3
            rw [h3]
            have := h (x / s) (y / s) (z / s) (by rw [div_pow, div_pow, div_pow, h2]; field_simp)
            positivity

        have hfac : ∀ a0 a1 a2 b c : ℝ, b^2 + c^2 = 1 → (∀ y z : ℝ, 0 ≤ a0 * y^2 + 2 * a1 * y * z + a2 * z^2) →
            a0 * b^2 + 2 * a1 * b * c + a2 * c^2 = 0 →
            ∀ y z : ℝ, a0 * y^2 + 2 * a1 * y * z + a2 * z^2 = (a0 + a2) * (c * y - b * z)^2 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hqx hb2 hmin2 hmin3 hext2 hext3
          intro a0 a1 a2 b c hbc h h0
          have key : 2 * ((a0 * b + a1 * c)^2 + (a1 * b + a2 * c)^2) = 0 := by
            apply hlin1 _ (a0 * (a0 * b + a1 * c)^2 + 2 * a1 * (a0 * b + a1 * c) * (a1 * b + a2 * c) + a2 * (a1 * b + a2 * c)^2) 0 0
            intro t
            have := h (b + t * (a0 * b + a1 * c)) (c + t * (a1 * b + a2 * c))
            nlinarith
          have h1 : a0 * b + a1 * c = 0 := by nlinarith [sq_nonneg (a0 * b + a1 * c), sq_nonneg (a1 * b + a2 * c)]
          have h2 : a1 * b + a2 * c = 0 := by nlinarith [sq_nonneg (a0 * b + a1 * c), sq_nonneg (a1 * b + a2 * c)]
          intro y z
          have e0 : a0 = (a0 + a2) * c^2 := by linear_combination (-a0) * hbc + b * h1 - c * h2
          have e1 : a1 = -(a0 + a2) * b * c := by linear_combination (-a1) * hbc + c * h1 + b * h2
          have e2 : a2 = (a0 + a2) * b^2 := by linear_combination (-a2) * hbc - b * h1 + c * h2
          linear_combination y^2 * e0 + 2 * y * z * e1 + z^2 * e2

        have hT5 : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ f0 f1 f2 g0 g1 g2 h0 h1 h2 b c : ℝ, b^2 + c^2 = 1 →
            (∀ y z : ℝ, 0 < y^2 + z^2 → 0 < f0 * y^2 + 2 * f1 * y * z + f2 * z^2) →
            (∀ y z : ℝ, 0 ≤ (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) * (h0 * y^2 + 2 * h1 * y * z + h2 * z^2) - (g0 * y^2 + 2 * g1 * y * z + g2 * z^2)^2) →
            (f0 * b^2 + 2 * f1 * b * c + f2 * c^2) * (h0 * b^2 + 2 * h1 * b * c + h2 * c^2) - (g0 * b^2 + 2 * g1 * b * c + g2 * c^2)^2 = 0 →
            SOS (fun x y z => x^2 * (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) + 2 * x * z * (g0 * y^2 + 2 * g1 * y * z + g2 * z^2) + z^2 * (h0 * y^2 + 2 * h1 * y * z + h2 * z^2)) := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hlin1 hqx hmin2 hmin3 hext2 hext3
          intro SOS hadd hsmul hsq hb4 hsub f0 f1 f2 g0 g1 g2 h0 h1 h2 b c hbc hf hD hD0
          have hfb := hf b c (by rw [hbc]; norm_num)
          obtain ⟨α, hα⟩ : ∃ α : ℝ, α * (f0 * b^2 + 2 * f1 * b * c + f2 * c^2) + (g0 * b^2 + 2 * g1 * b * c + g2 * c^2) = 0 :=
            ⟨-(g0 * b^2 + 2 * g1 * b * c + g2 * c^2) / (f0 * b^2 + 2 * f1 * b * c + f2 * c^2), by rw [div_mul_cancel₀ _ hfb.ne']; ring⟩
          obtain ⟨G0, hG0⟩ : ∃ G0, G0 = α * f0 + g0 := ⟨_, rfl⟩
          obtain ⟨G1, hG1⟩ : ∃ G1, G1 = α * f1 + g1 := ⟨_, rfl⟩
          obtain ⟨G2, hG2⟩ : ∃ G2, G2 = α * f2 + g2 := ⟨_, rfl⟩
          obtain ⟨H0, hH0⟩ : ∃ H0, H0 = α^2 * f0 + 2 * α * g0 + h0 := ⟨_, rfl⟩
          obtain ⟨H1, hH1⟩ : ∃ H1, H1 = α^2 * f1 + 2 * α * g1 + h1 := ⟨_, rfl⟩
          obtain ⟨H2, hH2⟩ : ∃ H2, H2 = α^2 * f2 + 2 * α * g2 + h2 := ⟨_, rfl⟩
          have hG : G0 * b^2 + 2 * G1 * b * c + G2 * c^2 = 0 := by
            rw [hG0, hG1, hG2]; linarith
          have hid : ∀ y z : ℝ, (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) * (H0 * y^2 + 2 * H1 * y * z + H2 * z^2) - (G0 * y^2 + 2 * G1 * y * z + G2 * z^2)^2
             = (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) * (h0 * y^2 + 2 * h1 * y * z + h2 * z^2) - (g0 * y^2 + 2 * g1 * y * z + g2 * z^2)^2 := by
            intro y z
            rw [hG0, hG1, hG2, hH0, hH1, hH2]; ring
          have hHnn : ∀ y z : ℝ, 0 ≤ H0 * y^2 + 2 * H1 * y * z + H2 * z^2 := by
            intro y z
            rcases (show 0 ≤ y^2 + z^2 by positivity).eq_or_lt with h | h
            · have hy : y = 0 := (hyz0 y z h).1
              have hz : z = 0 := (hyz0 y z h).2
              rw [hy, hz]; simp
            · have h1 := hf y z h
              have h2 := hD y z
              rw [← hid] at h2
              have h3 : 0 ≤ (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) * (H0 * y^2 + 2 * H1 * y * z + H2 * z^2) := by linear_combination h2 + sq_nonneg (G0 * y^2 + 2 * G1 * y * z + G2 * z^2)
              exact nonneg_of_mul_nonneg_right h3 h1
          have hHb : H0 * b^2 + 2 * H1 * b * c + H2 * c^2 = 0 := by
            have h1 := hid b c
            rw [hD0, hG] at h1
            have h2 : (f0 * b^2 + 2 * f1 * b * c + f2 * c^2) * (H0 * b^2 + 2 * H1 * b * c + H2 * c^2) = 0 := by linarith
            exact (mul_eq_zero.1 h2).resolve_left hfb.ne'
          have hHf := hfac H0 H1 H2 b c hbc hHnn hHb
          obtain ⟨k, hk⟩ : ∃ k, k = H0 + H2 := ⟨_, rfl⟩
          obtain ⟨m0, hm0⟩ : ∃ m0, m0 = c * G0 - 2 * b * G1 - c * G2 := ⟨_, rfl⟩
          obtain ⟨m1, hm1⟩ : ∃ m1, m1 = b * G0 + 2 * c * G1 - b * G2 := ⟨_, rfl⟩
          rw [← hk] at hHf
          have hGf : ∀ y z : ℝ, G0 * y^2 + 2 * G1 * y * z + G2 * z^2 = (c * y - b * z) * (m0 * y + m1 * z) := by
            intro y z
            have e0 : G0 = c * m0 := by rw [hm0]; linear_combination (-G0) * hbc + hG
            have e2 : G2 = -b * m1 := by rw [hm1]; linear_combination (-G2) * hbc + hG
            have e1 : 2 * G1 = c * m1 - b * m0 := by rw [hm0, hm1]; linear_combination (-2 * G1) * hbc
            linear_combination y^2 * e0 + y * z * e1 + z^2 * e2
          have hFid : ∀ x y z : ℝ, x^2 * (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) + 2 * x * z * (g0 * y^2 + 2 * g1 * y * z + g2 * z^2) + z^2 * (h0 * y^2 + 2 * h1 * y * z + h2 * z^2)
             = (x - α * z)^2 * (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) + 2 * (x - α * z) * z * ((c * y - b * z) * (m0 * y + m1 * z)) + z^2 * (k * (c * y - b * z)^2) := by
            intro x y z
            rw [← hHf, ← hGf, hG0, hG1, hG2, hH0, hH1, hH2]; ring
          have hXq : ∀ p q r : ℝ, SOS (fun x y z => (x - α * z)^2 * ((p * y + q * z)^2 + (r * z)^2)) := by
            intro p q r
            have h1 := hadd _ _ (hsq 0 0 (-α * q) p q (-α * p)) (hsq 0 0 (-α * r) 0 r 0)
            convert h1 using 1
            funext x y z
            ring
          have hkf : ∀ y z : ℝ, 0 ≤ k * (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) - (m0 * y + m1 * z)^2 := by
            intro y z
            have := hcpos (fun t => k * (f0 * (y + t * c)^2 + 2 * f1 * (y + t * c) * (z - t * b) + f2 * (z - t * b)^2) - (m0 * (y + t * c) + m1 * (z - t * b))^2)
            by_cases hl : c * y - b * z = 0
            · have := this (by fun_prop) (by
                intro t ht
                have h1 := hD (y + t * c) (z - t * b)
                rw [← hid, hHf, hGf] at h1
                have h2 : c * (y + t * c) - b * (z - t * b) = t := by linear_combination hl + t * hbc
                rw [h2] at h1
                have h3 : 0 ≤ t^2 * (k * (f0 * (y + t * c)^2 + 2 * f1 * (y + t * c) * (z - t * b) + f2 * (z - t * b)^2) - (m0 * (y + t * c) + m1 * (z - t * b))^2) := by
                  linarith
                exact nonneg_of_mul_nonneg_right h3 (by positivity))
              simpa using this
            · have h1 := hD y z
              rw [← hid, hHf, hGf] at h1
              have h3 : 0 ≤ (c * y - b * z)^2 * (k * (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) - (m0 * y + m1 * z)^2) := by
                linarith
              exact nonneg_of_mul_nonneg_right h3 (by positivity)
          have hk0 : 0 ≤ k := by
            have h1 := hHnn c (-b)
            rw [hHf] at h1
            have : c * c - b * -b = 1 := by linear_combination hbc
            rw [this] at h1
            simpa using h1
          rcases hk0.eq_or_lt with hk0 | hkpos
          · have hm : ∀ y z : ℝ, m0 * y + m1 * z = 0 := by
              intro y z
              have := hkf y z
              rw [← hk0] at this
              exact hsq0 _ (by linarith only [this])
            obtain ⟨p, q, r, hpq⟩ := hb2 f0 f1 f2 (by
              intro y z
              rcases (show 0 ≤ y^2 + z^2 by positivity).eq_or_lt with h | h
              · have hy : y = 0 := (hyz0 y z h).1
                have hz : z = 0 := (hyz0 y z h).2
                rw [hy, hz]; simp
              · exact (hf y z h).le)
            convert hXq p q r using 1
            funext x y z
            rw [hFid, hm, hpq, ← hk0]
            ring
          · obtain ⟨p, q, r, hpq⟩ := hb2 (k * f0 - m0^2) (k * f1 - m0 * m1) (k * f2 - m1^2) (by
              intro y z
              have := hkf y z
              linarith)
            have h1 := hsmul (1/k) _ (by positivity) (hadd _ _ (hsq 0 0 (-k * b - α * m1) m0 m1 (k * c - α * m0)) (hXq p q r))
            convert h1 using 1
            funext x y z
            rw [hFid, ← hpq]
            field_simp
            ring

        have hT4 : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ f0 f1 f2 g0 g1 g2 h0 h1 h2 : ℝ,
            (∀ y z : ℝ, 0 < y^2 + z^2 → 0 < f0 * y^2 + 2 * f1 * y * z + f2 * z^2) →
            (∀ y z : ℝ, 0 ≤ (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) * (h0 * y^2 + 2 * h1 * y * z + h2 * z^2) - (g0 * y^2 + 2 * g1 * y * z + g2 * z^2)^2) →
            SOS (fun x y z => x^2 * (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) + 2 * x * z * (g0 * y^2 + 2 * g1 * y * z + g2 * z^2) + z^2 * (h0 * y^2 + 2 * h1 * y * z + h2 * z^2)) := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hsq0 hcpos hlin1 hqx hmin3 hext3 hfac
          intro SOS hadd hsmul hsq hb4 hsub f0 f1 f2 g0 g1 g2 h0 h1 h2 hf hD
          have hf1 : ∀ y z : ℝ, y^2 + z^2 = 1 → 0 < f0 * y^2 + 2 * f1 * y * z + f2 * z^2 := fun y z h => hf y z (by rw [h]; norm_num)
          obtain ⟨b, c, hbc, hmin⟩ := hmin2 (fun y z => ((f0 * y^2 + 2 * f1 * y * z + f2 * z^2) * (h0 * y^2 + 2 * h1 * y * z + h2 * z^2) - (g0 * y^2 + 2 * g1 * y * z + g2 * z^2)^2) / (f0 * y^2 + 2 * f1 * y * z + f2 * z^2)^2) (by
            apply ContinuousOn.div
            · fun_prop
            · fun_prop
            · rintro ⟨y, z⟩ h
              have := hf1 y z h
              positivity)
          obtain ⟨e, he⟩ : ∃ e, e = ((f0 * b^2 + 2 * f1 * b * c + f2 * c^2) * (h0 * b^2 + 2 * h1 * b * c + h2 * c^2) - (g0 * b^2 + 2 * g1 * b * c + g2 * c^2)^2) / (f0 * b^2 + 2 * f1 * b * c + f2 * c^2)^2 := ⟨_, rfl⟩
          simp only [← he] at hmin
          have hfb := hf1 b c hbc
          have he0 : 0 ≤ e := by rw [he]; exact div_nonneg (hD b c) (by positivity)
          have h5 := hT5 SOS hadd hsmul hsq hb4 hsub f0 f1 f2 g0 g1 g2 (h0 - e * f0) (h1 - e * f1) (h2 - e * f2) b c hbc hf (by
            have := hext2 1 (fun y z => (f0 * y^2 + 2 * f1 * y * z + f2 * z^2) * ((h0 - e * f0) * y^2 + 2 * (h1 - e * f1) * y * z + (h2 - e * f2) * z^2) - (g0 * y^2 + 2 * g1 * y * z + g2 * z^2)^2)
              (by intro r y z; ring) (by
                intro y z hyz
                have h1 := hmin y z hyz
                rw [le_div_iff₀ (pow_pos (hf1 y z hyz) 2)] at h1
                linarith)
            exact this) (by
            rw [eq_div_iff (by positivity)] at he
            linarith)
          obtain ⟨p, q, r, hpq⟩ := hb2 f0 f1 f2 (by
              intro y z
              rcases (show 0 ≤ y^2 + z^2 by positivity).eq_or_lt with h | h
              · have hy : y = 0 := (hyz0 y z h).1
                have hz : z = 0 := (hyz0 y z h).2
                rw [hy, hz]; simp
              · exact (hf y z h).le)
          have h6 := hadd _ _ h5 (hsmul e _ he0 (hadd _ _ (hsq 0 0 q 0 0 p) (hsq 0 0 r 0 0 0)))
          convert h6 using 1
          funext x y z
          have := hpq y z
          linear_combination (e * z^2) * this

        have hQQ : ∀ a b c d e f a' b' c' d' e' f' : ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, (fun x y z : ℝ => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z)) * (a' * x^2 + b' * y^2 + c' * z^2 + d' * (x * y) + e' * (x * z) + f' * (y * z))) x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4
          intro a b c d e f a' b' c' d' e' f'
          refine ⟨![a * a', a * d' + d * a', a * e' + e * a', a * b' + b * a' + d * d', (a * f' + f * a' + d * e' + e * d')/2, a * c' + c * a' + e * e',
            (b * d' + d * b')/2, (d * f' + f * d' + b * e' + e * b')/2, (e * f' + f * e' + c * d' + d * c')/2, (c * e' + e * c')/2, b * b', b * f' + f * b', b * c' + c * b' + f * f', c * f' + f * c', c * c'], ?_⟩
          intro x y z
          simp
          ring

        have hQadd : ∀ F G : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, G x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, (fun x y z : ℝ => F x y z + G x y z) x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ
          rintro F G ⟨c, hc⟩ ⟨d, hd⟩
          refine ⟨fun i => c i + d i, fun x y z => ?_⟩
          simp only [hc, hd]
          ring

        have hQsub : ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, (fun x y z : ℝ => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z)) x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) := by
          clear hincl hlist heuler hpd hzero hlin hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4
          rintro F ⟨c, hc⟩ a1 a2 a3 b1 b2 b3 c1 c2 c3
          have hLL : ∀ a1 a2 a3 b1 b2 b3 : ℝ, ∃ a b c d e f : ℝ, ∀ x y z : ℝ, (a1 * x + a2 * y + a3 * z) * (b1 * x + b2 * y + b3 * z) = a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z) := by
            intro a1 a2 a3 b1 b2 b3
            exact ⟨a1 * b1, a2 * b2, a3 * b3, a1 * b2 + a2 * b1, a1 * b3 + a3 * b1, a2 * b3 + a3 * b2, fun x y z => by ring⟩
          have hquad : ∀ p1 p2 p3 p4 p5 p6 : ℝ, ∃ a b c d e f : ℝ, ∀ x y z : ℝ, p1 * (a1 * x + a2 * y + a3 * z)^2 + p2 * (b1 * x + b2 * y + b3 * z)^2 + p3 * (c1 * x + c2 * y + c3 * z)^2
             + p4 * ((a1 * x + a2 * y + a3 * z) * (b1 * x + b2 * y + b3 * z)) + p5 * ((a1 * x + a2 * y + a3 * z) * (c1 * x + c2 * y + c3 * z)) + p6 * ((b1 * x + b2 * y + b3 * z) * (c1 * x + c2 * y + c3 * z)) = a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z) := by
            intro p1 p2 p3 p4 p5 p6
            obtain ⟨u1, u2, u3, u4, u5, u6, hu⟩ := hLL a1 a2 a3 a1 a2 a3
            obtain ⟨v1, v2, v3, v4, v5, v6, hv⟩ := hLL b1 b2 b3 b1 b2 b3
            obtain ⟨w1, w2, w3, w4, w5, w6, hw⟩ := hLL c1 c2 c3 c1 c2 c3
            obtain ⟨r1, r2, r3, r4, r5, r6, hr⟩ := hLL a1 a2 a3 b1 b2 b3
            obtain ⟨s1, s2, s3, s4, s5, s6, hs⟩ := hLL a1 a2 a3 c1 c2 c3
            obtain ⟨t1, t2, t3, t4, t5, t6, ht⟩ := hLL b1 b2 b3 c1 c2 c3
            refine ⟨p1 * u1 + p2 * v1 + p3 * w1 + p4 * r1 + p5 * s1 + p6 * t1, p1 * u2 + p2 * v2 + p3 * w2 + p4 * r2 + p5 * s2 + p6 * t2, p1 * u3 + p2 * v3 + p3 * w3 + p4 * r3 + p5 * s3 + p6 * t3, p1 * u4 + p2 * v4 + p3 * w4 + p4 * r4 + p5 * s4 + p6 * t4, p1 * u5 + p2 * v5 + p3 * w5 + p4 * r5 + p5 * s5 + p6 * t5, p1 * u6 + p2 * v6 + p3 * w6 + p4 * r6 + p5 * s6 + p6 * t6, fun x y z => ?_⟩
            rw [sq (a1 * x + a2 * y + a3 * z), sq (b1 * x + b2 * y + b3 * z), sq (c1 * x + c2 * y + c3 * z), hu, hv, hw, hr, hs, ht]
            ring
          obtain ⟨u1, u2, u3, u4, u5, u6, hu⟩ := hLL a1 a2 a3 a1 a2 a3
          obtain ⟨v1, v2, v3, v4, v5, v6, hv⟩ := hLL b1 b2 b3 b1 b2 b3
          obtain ⟨w1, w2, w3, w4, w5, w6, hw⟩ := hLL c1 c2 c3 c1 c2 c3
          obtain ⟨r1, r2, r3, r4, r5, r6, hr⟩ := hquad (c 0) (c 3) (c 5) (c 1) (c 2) (2 * c 4)
          obtain ⟨s1, s2, s3, s4, s5, s6, hs⟩ := hquad 0 (c 10) (c 12) (2 * c 6) (2 * c 7) (c 11)
          obtain ⟨t1, t2, t3, t4, t5, t6, ht⟩ := hquad 0 0 (c 14) (2 * c 8) (2 * c 9) (c 13)
          have := hQadd _ _ (hQadd _ _ (hQQ u1 u2 u3 u4 u5 u6 r1 r2 r3 r4 r5 r6) (hQQ v1 v2 v3 v4 v5 v6 s1 s2 s3 s4 s5 s6)) (hQQ w1 w2 w3 w4 w5 w6 t1 t2 t3 t4 t5 t6)
          obtain ⟨d, hd⟩ := this
          refine ⟨d, fun x y z => ?_⟩
          rw [← hd x y z]
          simp only [← hu, ← hv, ← hw, ← hr, ← hs, ← ht, hc]
          ring

        have hQz : ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∀ x y z, 0 ≤ F x y z) → F 1 0 0 = 0 →
            ∃ c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 : ℝ, ∀ x y z : ℝ, F x y z = x^2 * (c3 * y^2 + 2 * c4 * y * z + c5 * z^2) + 2 * x * (c6 * y^3 + c7 * y^2 * z + c8 * y * z^2 + c9 * z^3) + (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub
          rintro F ⟨c, hc⟩ hnn h0
          have e0 : c 0 = 0 := by rw [hc] at h0; linarith
          have e1 : c 1 = 0 := by
            apply hlin1 _ (c 3) (2 * c 6) (c 10)
            intro t
            have := hnn 1 t 0
            rw [hc, e0] at this
            linarith
          have e2 : c 2 = 0 := by
            apply hlin1 _ (c 5) (2 * c 9) (c 14)
            intro t
            have := hnn 1 0 t
            rw [hc, e0] at this
            linarith
          refine ⟨c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14, fun x y z => ?_⟩
          rw [hc, e0, e1, e2]
          ring

        have hT3a : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∀ x y z, 0 ≤ F x y z) → F 1 0 0 = 0 → F 0 1 0 = 0 →
            (∀ s y z, 0 < y^2 + z^2 → 0 < F (s+1) y z + F (s-1) y z - 2 * F s y z) → SOS F := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hQQ hQadd hQsub
          intro SOS hadd hsmul hsq hb4 hsub F hF hnn hz1 hz2 hpdc
          obtain ⟨c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, hc⟩ := hQz F hF hnn hz1
          have e10 : c10 = 0 := by rw [hc] at hz2; linarith
          have e6 : 2 * c6 = 0 := by
            apply hlin1 _ c3 0 0
            intro t
            have := hnn t 1 0
            rw [hc, e10] at this
            linarith
          have e6' : c6 = 0 := by linarith
          have e11 : c11 = 0 := by
            apply hlin1 _ c12 c13 c14
            intro t
            have := hnn 0 1 t
            rw [hc, e10] at this
            linarith
          subst e10 e6' e11
          have hD0 : ∀ y z : ℝ, z ≠ 0 → 0 ≤ (c3 * y^2 + 2 * c4 * y * z + c5 * z^2) * (c12 * y^2 + 2 * (c13/2) * y * z + c14 * z^2) - (c7 * y^2 + 2 * (c8/2) * y * z + c9 * z^2)^2 := by
            intro y z hz
            have h1 := (hqx (c3 * y^2 + 2 * c4 * y * z + c5 * z^2) (c7 * y^2 * z + c8 * y * z^2 + c9 * z^3) (c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) (by
              intro x
              have := hnn x y z
              rw [hc] at this
              linarith)).2
            have h2 : 0 ≤ z^2 * ((c3 * y^2 + 2 * c4 * y * z + c5 * z^2) * (c12 * y^2 + 2 * (c13/2) * y * z + c14 * z^2) - (c7 * y^2 + 2 * (c8/2) * y * z + c9 * z^2)^2) := by
              linarith
            exact nonneg_of_mul_nonneg_right h2 (by positivity)
          have h4 := hT4 SOS hadd hsmul hsq hb4 hsub c3 c4 c5 c7 (c8/2) c9 c12 (c13/2) c14 (by
              intro y z h
              have := hpdc 0 y z h
              rw [hc, hc, hc] at this
              linarith) (by
              intro y z
              by_cases hz : z = 0
              · rw [hz]
                have := hcpos (fun z => (c3 * y^2 + 2 * c4 * y * z + c5 * z^2) * (c12 * y^2 + 2 * (c13/2) * y * z + c14 * z^2) - (c7 * y^2 + 2 * (c8/2) * y * z + c9 * z^2)^2) (by fun_prop) (fun t ht => hD0 y t ht.ne')
                exact this
              · exact hD0 y z hz)
          convert h4 using 1
          funext x y z
          rw [hc]
          ring

        have hT3b : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∀ x y z, 0 ≤ F x y z) → F 1 0 0 = 0 →
            ∀ α b e : ℝ, b^2 + e^2 = 1 → F α b e = 0 →
            (∀ s y z, 0 < y^2 + z^2 → 0 < F (s+1) y z + F (s-1) y z - 2 * F s y z) → SOS F := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQz
          intro SOS hadd hsmul hsq hb4 hsub F hF hnn hz1 α b e hbe hz2 hpdc
          have h1 := hT3a SOS hadd hsmul hsq hb4 hsub _ (hQsub F hF 1 α 0 0 b (-e) 0 e b) (fun x y z => hnn _ _ _)
            (by simpa using hz1) (by simpa using hz2) (by
              intro s y z h
              have h2 := hpdc (s + α * y) (0 * s + b * y + -e * z) (0 * s + e * y + b * z) (by
                have : (0 * s + b * y + -e * z)^2 + (0 * s + e * y + b * z)^2 = (b^2 + e^2) * (y^2 + z^2) := by ring
                rw [this, hbe, one_mul]
                exact h)
              convert h2 using 2
              · congr 2 <;> ring
              · congr 2 <;> ring)
          have h2 := hsub _ h1 1 (-α * b) (-α * e) 0 b e 0 (-e) b
          convert h2 using 1
          funext x y z
          congr 1
          · linear_combination (0:ℝ) * hbe
          · linear_combination (-y) * hbe
          · linear_combination (-z) * hbe

        have hT3 : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∀ x y z, 0 ≤ F x y z) → F 1 0 0 = 0 →
            (∀ s y z, 0 < y^2 + z^2 → 0 < F (s+1) y z + F (s-1) y z - 2 * F s y z) → SOS F := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hsq0 hcpos hlin1 hb2 hmin3 hext3 hfac hT5 hT4 hQsub hT3a
          intro SOS hadd hsmul hsq hb4 hsub F hF hnn hz1 hpdc
          obtain ⟨c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, hc⟩ := hQz F hF hnn hz1
          have hf : ∀ y z : ℝ, 0 < y^2 + z^2 → 0 < c3 * y^2 + 2 * c4 * y * z + c5 * z^2 := by
            intro y z h
            have := hpdc 0 y z h
            rw [hc, hc, hc] at this
            linarith
          have hD : ∀ y z : ℝ, 0 ≤ (c3 * y^2 + 2 * c4 * y * z + c5 * z^2) * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^3 + c7 * y^2 * z + c8 * y * z^2 + c9 * z^3)^2 := by
            intro y z
            exact (hqx _ _ _ (fun x => by have := hnn x y z; rw [hc] at this; exact this)).2
          have hf1 : ∀ y z : ℝ, y^2 + z^2 = 1 → 0 < c3 * y^2 + 2 * c4 * y * z + c5 * z^2 := fun y z h => hf y z (by rw [h]; norm_num)
          obtain ⟨b, e, hbe, hmin⟩ := hmin2 (fun y z => ((c3 * y^2 + 2 * c4 * y * z + c5 * z^2) * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^3 + c7 * y^2 * z + c8 * y * z^2 + c9 * z^3)^2) / (c3 * y^2 + 2 * c4 * y * z + c5 * z^2)^3) (by
            apply ContinuousOn.div
            · fun_prop
            · fun_prop
            · rintro ⟨y, z⟩ h
              have := hf1 y z h
              positivity)
          obtain ⟨m, hm⟩ : ∃ m, m = ((c3 * b^2 + 2 * c4 * b * e + c5 * e^2) * (c10 * b^4 + c11 * b^3 * e + c12 * b^2 * e^2 + c13 * b * e^3 + c14 * e^4) - (c6 * b^3 + c7 * b^2 * e + c8 * b * e^2 + c9 * e^3)^2) / (c3 * b^2 + 2 * c4 * b * e + c5 * e^2)^3 := ⟨_, rfl⟩
          simp only [← hm] at hmin
          have hfb := hf1 b e hbe
          have hm0 : 0 ≤ m := by rw [hm]; exact div_nonneg (hD b e) (by positivity)
          have hD' : ∀ y z : ℝ, 0 ≤ (c3 * y^2 + 2 * c4 * y * z + c5 * z^2) * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^3 + c7 * y^2 * z + c8 * y * z^2 + c9 * z^3)^2 - m * (c3 * y^2 + 2 * c4 * y * z + c5 * z^2)^3 := by
            have := hext2 2 (fun y z => (c3 * y^2 + 2 * c4 * y * z + c5 * z^2) * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^3 + c7 * y^2 * z + c8 * y * z^2 + c9 * z^3)^2 - m * (c3 * y^2 + 2 * c4 * y * z + c5 * z^2)^3)
              (by intro r y z; ring) (by
                intro y z hyz
                have h1 := hmin y z hyz
                rw [le_div_iff₀ (pow_pos (hf1 y z hyz) 3)] at h1
                linarith)
            exact this
          have hDb : (c3 * b^2 + 2 * c4 * b * e + c5 * e^2) * (c10 * b^4 + c11 * b^3 * e + c12 * b^2 * e^2 + c13 * b * e^3 + c14 * e^4) - (c6 * b^3 + c7 * b^2 * e + c8 * b * e^2 + c9 * e^3)^2 - m * (c3 * b^2 + 2 * c4 * b * e + c5 * e^2)^3 = 0 := by
            rw [eq_div_iff (by positivity)] at hm
            linarith
          obtain ⟨α, hα⟩ : ∃ α : ℝ, α * (c3 * b^2 + 2 * c4 * b * e + c5 * e^2) + (c6 * b^3 + c7 * b^2 * e + c8 * b * e^2 + c9 * e^3) = 0 :=
            ⟨-(c6 * b^3 + c7 * b^2 * e + c8 * b * e^2 + c9 * e^3) / (c3 * b^2 + 2 * c4 * b * e + c5 * e^2), by rw [div_mul_cancel₀ _ hfb.ne']; ring⟩
          have hQ : (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, (fun x y z : ℝ => F x y z + (0 * x^2 + (-m * c3) * y^2 + (-m * c5) * z^2 + 0 * (x * y) + 0 * (x * z) + (-m * (2 * c4)) * (y * z)) * (0 * x^2 + c3 * y^2 + c5 * z^2 + 0 * (x * y) + 0 * (x * z) + (2 * c4) * (y * z))) x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) := hQadd _ _ hF (hQQ _ _ _ _ _ _ _ _ _ _ _ _)
          have h1 := hT3b SOS hadd hsmul hsq hb4 hsub _ hQ (by
              intro x y z
              rcases (show 0 ≤ y^2 + z^2 by positivity).eq_or_lt with h | h
              · have hy : y = 0 := (hyz0 y z h).1
                have hz : z = 0 := (hyz0 y z h).2
                rw [hc, hy, hz]; simp
              · have h1 := hf y z h
                have h2 := hD' y z
                rw [hc]
                have h3 := sq_nonneg (x * (c3 * y^2 + 2 * c4 * y * z + c5 * z^2) + (c6 * y^3 + c7 * y^2 * z + c8 * y * z^2 + c9 * z^3))
                refine nonneg_of_mul_nonneg_right (a := c3 * y^2 + 2 * c4 * y * z + c5 * z^2) ?_ h1
                linear_combination h2 + h3) (by simp [hz1]) α b e hbe (by
                have h2 : (c3 * b^2 + 2 * c4 * b * e + c5 * e^2) * (F α b e + (0 * α^2 + (-m * c3) * b^2 + (-m * c5) * e^2 + 0 * (α * b) + 0 * (α * e) + (-m * (2 * c4)) * (b * e)) * (0 * α^2 + c3 * b^2 + c5 * e^2 + 0 * (α * b) + 0 * (α * e) + (2 * c4) * (b * e))) = 0 := by
                  rw [hc]
                  linear_combination hDb + (α * (c3 * b^2 + 2 * c4 * b * e + c5 * e^2) + (c6 * b^3 + c7 * b^2 * e + c8 * b * e^2 + c9 * e^3)) * hα
                exact (mul_eq_zero.1 h2).resolve_left hfb.ne') (by
                intro s y z h
                have := hpdc s y z h
                linarith)
          have h2 := hadd _ _ h1 (hsmul m _ hm0 (hsq 0 c3 c5 0 0 (2 * c4)))
          convert h2 using 1
          funext x y z
          ring

        have hT2a : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∀ x y z, 0 ≤ F x y z) → F 1 0 0 = 0 →
            F (0+1) 0 1 + F (0-1) 0 1 - 2 * F 0 0 1 = 0 → SOS F := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hT3a hT3b hT3
          intro SOS hadd hsmul hsq hb4 hsub F hF hnn hz1 hz2
          obtain ⟨c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, hc⟩ := hQz F hF hnn hz1
          have e5 : c5 = 0 := by
            rw [hc, hc, hc] at hz2
            linarith
          subst e5
          have hq : ∀ y z : ℝ, 0 ≤ c3 * y^2 + 2 * c4 * y * z + 0 * z^2 ∧ 0 ≤ (c3 * y^2 + 2 * c4 * y * z + 0 * z^2) * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^3 + c7 * y^2 * z + c8 * y * z^2 + c9 * z^3)^2 := by
            intro y z
            exact hqx _ _ _ (fun x => by have := hnn x y z; rw [hc] at this; exact this)
          have e4 : 2 * c4 = 0 := by
            apply hlin1 _ c3 0 0
            intro t
            have := (hq t 1).1
            linarith
          have e4' : c4 = 0 := by linarith
          subst e4'
          have e9 : c9 = 0 := by
            have := (hq 0 1).2
            exact hsq0 _ (by linarith only [this])
          subst e9
          have hc3 : 0 ≤ c3 := by simpa using (hq 1 0).1
          rcases hc3.eq_or_lt with h3 | h3
          · have hg : ∀ y z : ℝ, c6 * y^3 + c7 * y^2 * z + c8 * y * z^2 + 0 * z^3 = 0 := by
              intro y z
              have := (hq y z).2
              rw [← h3] at this
              exact hsq0 _ (by linarith only [this])
            have h1 := hb4 c10 c11 c12 c13 c14 (by
              intro y z
              have := hnn 0 y z
              rw [hc] at this
              linarith)
            convert h1 using 1
            funext x y z
            rw [hc, hg, ← h3]
            ring
          · have hb0 : ∀ y z : ℝ, y ≠ 0 → 0 ≤ c3 * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^2 + c7 * y * z + c8 * z^2)^2 := by
              intro y z hy
              have h1 := (hq y z).2
              have h2 : 0 ≤ y^2 * (c3 * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^2 + c7 * y * z + c8 * z^2)^2) := by
                linarith
              exact nonneg_of_mul_nonneg_right h2 (by positivity)
            have hb : ∀ y z : ℝ, 0 ≤ c3 * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^2 + c7 * y * z + c8 * z^2)^2 := by
              intro y z
              by_cases hy : y = 0
              · rw [hy]
                exact hcpos (fun y => c3 * (c10 * y^4 + c11 * y^3 * z + c12 * y^2 * z^2 + c13 * y * z^3 + c14 * z^4) - (c6 * y^2 + c7 * y * z + c8 * z^2)^2) (by fun_prop) (fun t ht => hb0 t z ht.ne')
              · exact hb0 y z hy
            have h1 := hb4 (c3 * c10 - c6^2) (c3 * c11 - 2 * c6 * c7) (c3 * c12 - 2 * c6 * c8 - c7^2) (c3 * c13 - 2 * c7 * c8) (c3 * c14 - c8^2) (by
              intro y z
              have := hb y z
              linarith)
            have h2 := hsmul (1/c3) _ (by positivity) (hadd _ _ (hsq 0 c6 c8 c3 0 c7) h1)
            convert h2 using 1
            funext x y z
            rw [hc]
            field_simp
            ring

        have hT2 : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∀ x y z, 0 ≤ F x y z) → F 1 0 0 = 0 → SOS F := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hT3a hT3b
          intro SOS hadd hsmul hsq hb4 hsub F hF hnn hz1
          by_cases hpdc : ∀ s y z, 0 < y^2 + z^2 → 0 < F (s+1) y z + F (s-1) y z - 2 * F s y z
          · exact hT3 SOS hadd hsmul hsq hb4 hsub F hF hnn hz1 hpdc
          · push Not at hpdc
            obtain ⟨s, b, e, hbe, hle⟩ := hpdc
            obtain ⟨c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, hc⟩ := hQz F hF hnn hz1
            have hq := (hqx _ _ _ (fun x => by have := hnn x b e; rw [hc] at this; exact this)).1
            have h0 : F (0+1) b e + F (0-1) b e - 2 * F 0 b e = 0 := by
              rw [hc, hc, hc] at hle ⊢
              linarith
            have h1 := hT2a SOS hadd hsmul hsq hb4 hsub _ (hQsub F hF 1 0 0 0 e b 0 (-b) e) (fun x y z => hnn _ _ _)
              (by simpa using hz1) (by simpa using h0)
            have h2 := hsub _ h1 1 0 0 0 (e / (b^2 + e^2)) (-b / (b^2 + e^2)) 0 (b / (b^2 + e^2)) (e / (b^2 + e^2))
            convert h2 using 1
            funext x y z
            have hne := hbe.ne'
            congr 1
            · ring
            · field_simp; ring
            · field_simp; ring

        have hT2g : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∀ x y z, 0 ≤ F x y z) → ∀ u v w : ℝ, u^2 + v^2 + w^2 = 1 → F u v w = 0 → SOS F := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQz hT3a hT3b hT3 hT2a
          intro SOS hadd hsmul hsq hb4 hsub F hF hnn u v w huvw hz
          by_cases hu : u = 0
          · by_cases hv : v = 0
            · have hw : w ≠ 0 := by
                rintro rfl
                rw [hu, hv] at huvw
                norm_num at huvw
              have h1 := hT2 SOS hadd hsmul hsq hb4 hsub _ (hQsub F hF u 1 0 v 0 1 w 0 0) (fun x y z => hnn _ _ _) (by simpa using hz)
              have h2 := hsub _ h1 0 0 (1/w) 1 0 (-u/w) 0 1 (-v/w)
              convert h2 using 1
              funext x y z
              congr 1 <;> field_simp <;> ring
            · have h1 := hT2 SOS hadd hsmul hsq hb4 hsub _ (hQsub F hF u 1 0 v 0 0 w 0 1) (fun x y z => hnn _ _ _) (by simpa using hz)
              have h2 := hsub _ h1 0 (1/v) 0 1 (-u/v) 0 0 (-w/v) 1
              convert h2 using 1
              funext x y z
              congr 1 <;> field_simp <;> ring
          · have h1 := hT2 SOS hadd hsmul hsq hb4 hsub _ (hQsub F hF u 0 0 v 1 0 w 0 1) (fun x y z => hnn _ _ _) (by simpa using hz)
            have h2 := hsub _ h1 (1/u) 0 0 (-v/u) 1 0 (-w/u) 0 1
            convert h2 using 1
            funext x y z
            congr 1 <;> field_simp <;> ring

        have hT1 : ∀ SOS : (ℝ → ℝ → ℝ → ℝ) → Prop,
            (∀ F G, SOS F → SOS G → SOS (fun x y z => F x y z + G x y z)) →
            (∀ (c : ℝ) F, 0 ≤ c → SOS F → SOS (fun x y z => c * F x y z)) →
            (∀ a b c d e f : ℝ, SOS (fun x y z => (a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z))^2)) →
            (∀ a0 a1 a2 a3 a4 : ℝ, (∀ y z : ℝ, 0 ≤ a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4) →
              SOS (fun _ y z => a0 * y^4 + a1 * y^3 * z + a2 * y^2 * z^2 + a3 * y * z^3 + a4 * z^4)) →
            (∀ F, SOS F → ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ, SOS (fun x y z => F (a1 * x + a2 * y + a3 * z) (b1 * x + b2 * y + b3 * z) (c1 * x + c2 * y + c3 * z))) →
            ∀ F : ℝ → ℝ → ℝ → ℝ, (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, F x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) → (∀ x y z, 0 ≤ F x y z) → SOS F := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hext2 hfac hT5 hT4 hQsub hQz hT3a hT3b hT3 hT2a hT2
          intro SOS hadd hsmul hsq hb4 hsub F hF hnn
          obtain ⟨c, hc⟩ := id hF
          obtain ⟨u, v, w, huvw, hmin⟩ := hmin3 F (by simp only [hc]; fun_prop)
          obtain ⟨m, hm⟩ : ∃ m, m = F u v w := ⟨_, rfl⟩
          rw [← hm] at hmin
          have hm0 : 0 ≤ m := by rw [hm]; exact hnn _ _ _
          have hQ : (∃ κ : Fin 15 → ℝ, ∀ x y z : ℝ, (fun x y z : ℝ => F x y z + ((-m) * x^2 + (-m) * y^2 + (-m) * z^2 + 0 * (x * y) + 0 * (x * z) + 0 * (y * z)) * (1 * x^2 + 1 * y^2 + 1 * z^2 + 0 * (x * y) + 0 * (x * z) + 0 * (y * z))) x y z = κ 0 * x^4 + κ 1 * x^3 * y + κ 2 * x^3 * z + x^2 * (κ 3 * y^2 + 2 * κ 4 * y * z + κ 5 * z^2) + 2 * x * (κ 6 * y^3 + κ 7 * y^2 * z + κ 8 * y * z^2 + κ 9 * z^3) + (κ 10 * y^4 + κ 11 * y^3 * z + κ 12 * y^2 * z^2 + κ 13 * y * z^3 + κ 14 * z^4)) := hQadd _ _ hF (hQQ _ _ _ _ _ _ _ _ _ _ _ _)
          have h1 := hT2g SOS hadd hsmul hsq hb4 hsub _ hQ (by
            have := hext3 1 (fun x y z : ℝ => F x y z - m * (x^2 + y^2 + z^2)^2) (by
              intro r x y z
              simp only [hc]
              ring) (by
              intro x y z h
              rw [h]
              have := hmin x y z h
              linarith)
            intro x y z
            have := this x y z
            linarith) u v w huvw (by
            rw [← hm]
            linear_combination (-m) * (u^2 + v^2 + w^2 + 1) * huvw)
          have h2 := hadd _ _ h1 (hsmul m _ hm0 (hsq 1 1 1 0 0 0))
          convert h2 using 1
          funext x y z
          ring

        have hevalaeval : ∀ (n m : ℕ) (g : Fin n → MvPolynomial (Fin m) ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ),
            MvPolynomial.eval x (MvPolynomial.aeval g p) = MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) p := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1
          intro n m g p x
          induction p using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
          | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

        have hsosaeval : ∀ (n m d : ℕ) (g : Fin n → MvPolynomial (Fin m) ℝ) (p : MvPolynomial (Fin n) ℝ),
            (∀ i, (g i).IsHomogeneous 1) → p ∈ sosForms n d → MvPolynomial.aeval g p ∈ sosForms m d := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval
          rintro n m d g p hg ⟨k, h, hh, rfl⟩
          refine ⟨k, fun i => MvPolynomial.aeval g (h i), fun i => ?_, by simp⟩
          simpa using (hh i).aeval g hg

        have hup : ∀ (m n d : ℕ), m ≤ n → (∃ p ∈ nonnegativeForms m (2 * d), p ∉ sosForms m d) →
            (∃ p ∈ nonnegativeForms n (2 * d), p ∉ sosForms n d) := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval
          rintro m n d hmn ⟨p, ⟨hp1, hp2⟩, hp3⟩
          refine ⟨MvPolynomial.rename (Fin.castLE hmn) p, ⟨hp1.rename_isHomogeneous, fun x => ?_⟩, fun hs => hp3 ?_⟩
          · rw [MvPolynomial.eval_rename]
            exact hp2 _
          · have := hsosaeval n m d (fun i => if h : (i : ℕ) < m then MvPolynomial.X ⟨i, h⟩ else 0) _ (by
              intro i
              split_ifs
              · exact MvPolynomial.isHomogeneous_X _ _
              · exact MvPolynomial.isHomogeneous_zero _ _ _) hs
            rw [MvPolynomial.aeval_rename] at this
            convert this using 1
            have e : ((fun i : Fin n => if h : (i : ℕ) < m then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin m) ℝ) else 0) ∘ Fin.castLE hmn) = MvPolynomial.X := by
              funext i
              simp
            rw [e]
            simp

        have hsqzero : ∀ (n k : ℕ) (h : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ),
            MvPolynomial.eval x (∑ i, h i ^ 2) = 0 → ∀ i, MvPolynomial.eval x (h i) = 0 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval hsosaeval hup
          intro n k h x hx i
          simp only [map_sum, map_pow] at hx
          rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at hx
          have := hx i (Finset.mem_univ i)
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this

        have hcl : ∃ p ∈ nonnegativeForms 4 (2 * 2), p ∉ sosForms 4 2 := by
          clear hincl hlist heuler hpd hzero hlin hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval hsosaeval hup
          let p : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 + MvPolynomial.X 3 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C (-4) * ((MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 2 * MvPolynomial.X 3))
          have hpe : ∀ x : Fin 4 → ℝ, MvPolynomial.eval x p = x 0 ^ 4 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 3 ^ 2 + x 3 ^ 2 * x 1 ^ 2 + (-4) * ((x 0 * x 1) * (x 2 * x 3)) := by
            intro x
            simp [p]
          refine ⟨p, ⟨?_, ?_⟩, ?_⟩
          · have hX := fun i : Fin 4 => MvPolynomial.isHomogeneous_X ℝ i
            have hX2 := fun i : Fin 4 => MvPolynomial.isHomogeneous_X_pow (R := ℝ) i 2
            refine ((((MvPolynomial.isHomogeneous_X_pow (R := ℝ) 0 4).add ((hX2 1).mul (hX2 2))).add ((hX2 2).mul (hX2 3))).add ((hX2 3).mul (hX2 1))).add ?_
            simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (-4 : ℝ)).mul (((hX 0).mul (hX 1)).mul ((hX 2).mul (hX 3)))
          · intro x
            rw [hpe]
            rcases le_total 0 (x 1 * x 2) with h | h
            · have h1 := mul_nonneg h (sq_nonneg (x 0 - x 3))
              linarith [sq_nonneg (x 0 ^ 2 - x 1 * x 2), sq_nonneg (x 3 * (x 1 - x 2))]
            · have h1 := mul_nonneg (neg_nonneg.2 h) (sq_nonneg (x 0 + x 3))
              linarith [sq_nonneg (x 0 ^ 2 + x 1 * x 2), sq_nonneg (x 3 * (x 1 + x 2))]
          · rintro ⟨k, h, hh, hp⟩
            have hz : ∀ x : Fin 4 → ℝ, MvPolynomial.eval x p = 0 → ∀ i, MvPolynomial.eval x (h i) = 0 := by
              intro x hx
              rw [hp] at hx
              exact hsqzero _ _ _ _ hx
            have hz0 : ∀ i, MvPolynomial.eval ![1, 0, 0, 0] (h i) = 0 := by
              intro i
              obtain ⟨a, ha⟩ := hquad 4 (h i) (hh i)
              have h1 := hz ![1, 1, 1, 1] (by rw [hpe]; simp; norm_num) i
              have h2 := hz ![1, 1, -1, -1] (by rw [hpe]; simp; norm_num) i
              have h3 := hz ![1, -1, 1, -1] (by rw [hpe]; simp; norm_num) i
              have h4 := hz ![1, -1, -1, 1] (by rw [hpe]; simp; norm_num) i
              have h5 := hz ![0, 1, 0, 0] (by rw [hpe]; simp) i
              have h6 := hz ![0, 0, 1, 0] (by rw [hpe]; simp) i
              have h7 := hz ![0, 0, 0, 1] (by rw [hpe]; simp) i
              rw [ha] at h1 h2 h3 h4 h5 h6 h7 ⊢
              simp [Fin.sum_univ_four] at h1 h2 h3 h4 h5 h6 h7 ⊢
              linarith
            have : MvPolynomial.eval ![1, 0, 0, 0] p = 0 := by
              rw [hp]
              simp [hz0]
            rw [hpe] at this
            simp at this

        have hbd : ∀ α β γ δ : ℝ, (∀ t : ℝ, (α + β * t + γ * t^2 + δ * t^3)^2 ≤ 1) → γ = 0 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval hsosaeval hup hsqzero hcl
          intro α β γ δ h
          have h1 : ∀ t : ℝ, -1 ≤ α + γ * t^2 ∧ α + γ * t^2 ≤ 1 := by
            intro t
            have a1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by have := h t; rw [sq] at this; exact this))
            have a2 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by have := h (-t); rw [sq] at this; exact this))
            constructor
            · linarith [a1.1, a2.1]
            · linarith [a1.2, a2.2]
          apply le_antisymm
          · have := hcpos (fun t => t^2 - α * t^2 - γ) (by fun_prop) (by
              intro t ht
              have h2 := (h1 (1/t)).2
              have : t^2 - α * t^2 - γ = t^2 * (1 - (α + γ * (1/t)^2)) := by field_simp; ring
              rw [this]
              apply mul_nonneg (by positivity) (by linarith))
            simp at this
            linarith
          · have := hcpos (fun t => t^2 + α * t^2 + γ) (by fun_prop) (by
              intro t ht
              have h2 := (h1 (1/t)).1
              have : t^2 + α * t^2 + γ = t^2 * (1 + (α + γ * (1/t)^2)) := by field_simp; ring
              rw [this]
              apply mul_nonneg (by positivity) (by linarith))
            simp at this
            linarith

        have hdvd : ∀ h : MvPolynomial (Fin 3) ℝ, (∀ x : Fin 3 → ℝ, x 0 = 0 → MvPolynomial.eval x h = 0) → ∃ q, h = q * MvPolynomial.X 0 := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval hsosaeval hup hsqzero hcl hbd
          intro h hx
          have h0 : (MvPolynomial.finSuccEquiv ℝ 2 h).coeff 0 = 0 := by
            apply MvPolynomial.funext
            intro s
            have h1 := MvPolynomial.eval_eq_eval_mv_eval' s 0 h
            rw [hx _ (by simp)] at h1
            rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
            rw [map_zero]
            exact h1.symm
          obtain ⟨R, hR⟩ := Polynomial.X_dvd_iff.2 h0
          refine ⟨(MvPolynomial.finSuccEquiv ℝ 2).symm R, ?_⟩
          apply (MvPolynomial.finSuccEquiv ℝ 2).injective
          rw [hR, map_mul, AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero, mul_comm]

        have hquot : ∀ (d : ℕ) (q : MvPolynomial (Fin 3) ℝ), (q * MvPolynomial.X 0).IsHomogeneous (d+1) → q.IsHomogeneous d := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval hsosaeval hup hsqzero hcl hbd hdvd
          intro d q hq m hm
          have h1 : MvPolynomial.coeff (m + Finsupp.single 0 1) (q * MvPolynomial.X 0) ≠ 0 := by
            rw [MvPolynomial.coeff_mul_X]
            exact hm
          have h2 := hq h1
          rw [map_add] at h2
          have h3 : Finsupp.weight (1 : Fin 3 → ℕ) (Finsupp.single 0 1) = 1 := by
            rw [Finsupp.weight_single]
            simp
          rw [h3] at h2
          exact Nat.add_right_cancel h2

        have hred : ∀ (d : ℕ) (p : MvPolynomial (Fin 3) ℝ), MvPolynomial.X 0 ^ 2 * p ∈ sosForms 3 (d+1) → p ∈ sosForms 3 d := by
          clear hincl hlist heuler hpd hzero hlin hquad hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval hsosaeval hup hcl hbd
          rintro d p ⟨k, h, hh, hp⟩
          have hz : ∀ i, ∀ x : Fin 3 → ℝ, x 0 = 0 → MvPolynomial.eval x (h i) = 0 := by
            intro i x hx
            apply hsqzero 3 k h x
            rw [← hp]
            simp [hx]
          choose q hq using fun i => hdvd (h i) (hz i)
          refine ⟨k, q, fun i => hquot d (q i) (by rw [← hq]; exact hh i), ?_⟩
          have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (MvPolynomial.X_ne_zero _)
          apply mul_left_cancel₀ h0
          rw [hp, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hq i]
          ring

        have hmot : ∀ d : ℕ, 3 ≤ d → ∃ p ∈ nonnegativeForms 3 (2 * d), p ∉ sosForms 3 d := by
          clear hincl hlist hzero hlin hd0 hd1 hn0 heval hn1 huni hn2 hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQQ hQadd hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hT1 hevalaeval hsosaeval hup hcl hdvd hquot
          intro d hd
          obtain ⟨k, rfl⟩ : ∃ k, d = 3 + k := ⟨d - 3, by omega⟩
          let M : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 4 + MvPolynomial.C (-3) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2)
          have hMe : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x M = x 0 ^ 6 + x 1 ^ 4 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 4 + (-3) * (x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2) := by
            intro x
            simp [M]
          have hMnn : ∀ x : Fin 3 → ℝ, 0 ≤ MvPolynomial.eval x M := by
            intro x
            rw [hMe]
            obtain ⟨t, ht⟩ : ∃ t, t = x 0 ^ 2 := ⟨_, rfl⟩
            obtain ⟨u, hu⟩ : ∃ u, u = x 1 ^ 2 := ⟨_, rfl⟩
            obtain ⟨v, hv⟩ : ∃ v, v = x 2 ^ 2 := ⟨_, rfl⟩
            have ht0 : 0 ≤ t := by rw [ht]; positivity
            have hu0 : 0 ≤ u := by rw [hu]; positivity
            have hv0 : 0 ≤ v := by rw [hv]; positivity
            have e : x 0 ^ 6 + x 1 ^ 4 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 4 + (-3) * (x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2) = t^3 + (u * v) * (u + v - 3 * t) := by
              rw [ht, hu, hv]; ring
            rw [e]
            rcases le_total 0 (u + v - 3 * t) with h | h
            · positivity
            · have h1 := mul_nonneg (sq_nonneg (u - v)) (neg_nonneg.2 h)
              have h2 := mul_nonneg (show 0 ≤ u + v + t by positivity) (sq_nonneg (u + v - 2 * t))
              linarith
          have hMh : M.IsHomogeneous 6 := by
            have hX := fun (i : Fin 3) (n : ℕ) => MvPolynomial.isHomogeneous_X_pow (R := ℝ) i n
            refine (((hX 0 6).add ((hX 1 4).mul (hX 2 2))).add ((hX 1 2).mul (hX 2 4))).add ?_
            simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (-3 : ℝ)).mul (((hX 0 2).mul (hX 1 2)).mul (hX 2 2))
          have hMs : M ∉ sosForms 3 3 := by
            rintro ⟨k, h, hh, hp⟩
            have hz : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x M = 0 → ∀ i, MvPolynomial.eval x (h i) = 0 := by
              intro x hx
              rw [hp] at hx
              exact hsqzero _ _ _ _ hx
            have hle : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x M = 1 → ∀ i, (MvPolynomial.eval x (h i))^2 ≤ 1 := by
              intro x hx i
              rw [hp] at hx
              simp only [map_sum, map_pow] at hx
              rw [← hx]
              exact Finset.single_le_sum (f := fun i => (MvPolynomial.eval x (h i))^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
            have hz0 : ∀ i, MvPolynomial.eval ![1, 0, 0] (h i) = 0 := by
              intro i
              obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hc⟩ : ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℝ, ∀ x : Fin 3 → ℝ, MvPolynomial.eval x (h i) = c0 * x 0 ^ 3 + c1 * x 0 ^ 2 * x 1 + c2 * x 0 ^ 2 * x 2 + c3 * x 0 * x 1 ^ 2 + c4 * x 0 * x 1 * x 2 + c5 * x 0 * x 2 ^ 2 + c6 * x 1 ^ 3 + c7 * x 1 ^ 2 * x 2 + c8 * x 1 * x 2 ^ 2 + c9 * x 2 ^ 3 := by
                choose a ha using fun j => hquad 3 _ (hpd 3 2 (h i) (hh i) j)
                refine ⟨a 0 0 0 / 3, (a 0 0 1 + a 0 1 0 + a 1 0 0) / 3, (a 0 0 2 + a 0 2 0 + a 2 0 0) / 3, (a 0 1 1 + a 1 0 1 + a 1 1 0) / 3,
                  (a 0 1 2 + a 0 2 1 + a 1 0 2 + a 1 2 0 + a 2 0 1 + a 2 1 0) / 3, (a 0 2 2 + a 2 0 2 + a 2 2 0) / 3, a 1 1 1 / 3,
                  (a 1 1 2 + a 1 2 1 + a 2 1 1) / 3, (a 1 2 2 + a 2 1 2 + a 2 2 1) / 3, a 2 2 2 / 3, fun x => ?_⟩
                have := heuler 3 2 (h i) (hh i) x
                simp only [ha, Fin.sum_univ_three] at this
                push_cast at this
                linarith
              have h1 := hz ![1, 1, 1] (by rw [hMe]; simp; norm_num) i
              have h2 := hz ![1, 1, -1] (by rw [hMe]; simp; norm_num) i
              have h3 := hz ![1, -1, 1] (by rw [hMe]; simp; norm_num) i
              have h4 := hz ![1, -1, -1] (by rw [hMe]; simp; norm_num) i
              have h5 : c3 = 0 := by
                apply hbd c0 c1 c3 c6
                intro t
                have := hle ![1, t, 0] (by rw [hMe]; simp) i
                rw [hc] at this
                simpa using this
              have h6 : c5 = 0 := by
                apply hbd c0 c2 c5 c9
                intro t
                have := hle ![1, 0, t] (by rw [hMe]; simp) i
                rw [hc] at this
                simpa using this
              rw [hc] at h1 h2 h3 h4 ⊢
              simp at h1 h2 h3 h4 ⊢
              linarith
            have : MvPolynomial.eval ![1, 0, 0] M = 0 := by
              rw [hp]
              simp [hz0]
            rw [hMe] at this
            simp at this
          refine ⟨MvPolynomial.X 0 ^ (2 * k) * M, ⟨?_, ?_⟩, ?_⟩
          · have := (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) (2 * k)).mul hMh
            convert this using 1
            ring
          · intro x
            rw [map_mul, map_pow, pow_mul]
            exact mul_nonneg (by positivity) (hMnn x)
          · induction k with
            | zero => simpa using hMs
            | succ k ih =>
              intro hs
              apply ih (by omega)
              apply hred
              have e : MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 ^ (2 * k) * M) = MvPolynomial.X 0 ^ (2 * (k + 1)) * M := by
                rw [← mul_assoc, ← pow_add]
                congr 2
                ring
              rw [e]
              exact hs

        have htern : nonnegativeForms 3 (2 * 2) ⊆ sosForms 3 2 := by
          clear hincl hlist hzero hlin hd0 hd1 hn0 heval hn1 huni hyz0 hsq0 hcpos hlin1 hqx hb2 hmin2 hmin3 hext2 hext3 hfac hT5 hT4 hQsub hQz hT3a hT3b hT3 hT2a hT2 hT2g hup hsqzero hcl hbd hdvd hquot hred hmot
          rintro p ⟨hp, hpnn⟩
          have hsosadd : ∀ (n d : ℕ) (p q : MvPolynomial (Fin n) ℝ), p ∈ sosForms n d → q ∈ sosForms n d → p + q ∈ sosForms n d := by
            rintro n d p q ⟨k, h, hh, rfl⟩ ⟨k', h', hh', rfl⟩
            refine ⟨k + k', Fin.append h h', ?_, ?_⟩
            · intro i
              refine Fin.addCases (fun i => ?_) (fun i => ?_) i
              · rw [Fin.append_left]; exact hh i
              · rw [Fin.append_right]; exact hh' i
            · rw [Fin.sum_univ_add]
              simp
          have hl3 : ∀ a b c : ℝ, (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
            intro a b c
            have : ∀ (a : ℝ) (i : Fin 3), (MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
              intro a i
              simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a).mul (MvPolynomial.isHomogeneous_X ℝ i)
            exact ((this a 0).add (this b 1)).add (this c 2)
          obtain ⟨q, hq, hqe⟩ := hT1 (fun F => ∃ p ∈ sosForms 3 2, ∀ x : Fin 3 → ℝ, MvPolynomial.eval x p = F (x 0) (x 1) (x 2))
            (by
              rintro F G ⟨p, hp, hpe⟩ ⟨q, hq, hqe⟩
              exact ⟨p + q, hsosadd _ _ _ _ hp hq, fun x => by rw [map_add, hpe, hqe]⟩)
            (by
              rintro c F hc ⟨p, ⟨k, h, hh, rfl⟩, hpe⟩
              refine ⟨MvPolynomial.C c * ∑ i, h i ^ 2, ⟨k, fun i => MvPolynomial.C (√c) * h i, fun i => ?_, ?_⟩, fun x => by rw [map_mul, hpe, MvPolynomial.eval_C]⟩
              · simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (√c)).mul (hh i)
              · rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                rw [mul_pow, ← map_pow, Real.sq_sqrt hc])
            (by
              intro a b c d e f
              refine ⟨_, ⟨1, fun _ => MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 1 ^ 2 + MvPolynomial.C c * MvPolynomial.X 2 ^ 2 + MvPolynomial.C d * (MvPolynomial.X 0 * MvPolynomial.X 1) + MvPolynomial.C e * (MvPolynomial.X 0 * MvPolynomial.X 2) + MvPolynomial.C f * (MvPolynomial.X 1 * MvPolynomial.X 2), fun _ => ?_, rfl⟩, fun x => by simp⟩
              have h1 : ∀ (a : ℝ) (i : Fin 3), (MvPolynomial.C a * MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
                intro a i
                simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a).mul (MvPolynomial.isHomogeneous_X_pow (R := ℝ) i 2)
              have h2 : ∀ (a : ℝ) (i j : Fin 3), (MvPolynomial.C a * (MvPolynomial.X i * MvPolynomial.X j) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 := by
                intro a i j
                simpa using (MvPolynomial.isHomogeneous_C (Fin 3) a).mul ((MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ j))
              exact ((((h1 a 0).add (h1 b 1)).add (h1 c 2)).add (h2 d 0 1)).add (h2 e 0 2) |>.add (h2 f 1 2))
            (by
              intro a0 a1 a2 a3 a4 hnn
              have hm : ∀ (a : ℝ) (i j : ℕ), i + j = 4 → (MvPolynomial.C a * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) : MvPolynomial (Fin 2) ℝ).IsHomogeneous (2 * 2) := by
                intro a i j hij
                have := (MvPolynomial.isHomogeneous_C (Fin 2) a).mul ((MvPolynomial.isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) i).mul (MvPolynomial.isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) j))
                rwa [hij] at this
              have h1 := hn2 2 (show (MvPolynomial.C a0 * (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 0) + MvPolynomial.C a1 * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 1) + MvPolynomial.C a2 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) + MvPolynomial.C a3 * (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 3) + MvPolynomial.C a4 * (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 4) : MvPolynomial (Fin 2) ℝ) ∈ nonnegativeForms 2 (2 * 2) from
                ⟨((((hm a0 4 0 rfl).add (hm a1 3 1 rfl)).add (hm a2 2 2 rfl)).add (hm a3 1 3 rfl)).add (hm a4 0 4 rfl), fun x => by
                  have := hnn (x 0) (x 1)
                  simp
                  linarith⟩)
              refine ⟨_, hsosaeval 2 3 2 ![MvPolynomial.X 1, MvPolynomial.X 2] _ ?_ h1, ?_⟩
              · intro i
                fin_cases i
                · exact MvPolynomial.isHomogeneous_X _ _
                · exact MvPolynomial.isHomogeneous_X _ _
              · intro x
                rw [hevalaeval]
                simp
                ring)
            (by
              rintro F ⟨p, hp, hpe⟩ a1 a2 a3 b1 b2 b3 c1 c2 c3
              refine ⟨_, hsosaeval 3 3 2 ![MvPolynomial.C a1 * MvPolynomial.X 0 + MvPolynomial.C a2 * MvPolynomial.X 1 + MvPolynomial.C a3 * MvPolynomial.X 2, MvPolynomial.C b1 * MvPolynomial.X 0 + MvPolynomial.C b2 * MvPolynomial.X 1 + MvPolynomial.C b3 * MvPolynomial.X 2, MvPolynomial.C c1 * MvPolynomial.X 0 + MvPolynomial.C c2 * MvPolynomial.X 1 + MvPolynomial.C c3 * MvPolynomial.X 2] _ ?_ hp, ?_⟩
              · intro i
                fin_cases i
                · exact hl3 _ _ _
                · exact hl3 _ _ _
                · exact hl3 _ _ _
              · intro x
                rw [hevalaeval, hpe]
                simp)
            (fun x y z => MvPolynomial.eval ![x, y, z] p)
            (by
              choose a ha using fun i => fun j => hquad 3 _ (hpd 3 2 _ (hpd 3 3 p hp i) j)
              have hterm : ∀ i j : Fin 3, ∃ a b c d e f : ℝ, ∀ x y z : ℝ, MvPolynomial.eval ![x, y, z] (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) = a * x^2 + b * y^2 + c * z^2 + d * (x * y) + e * (x * z) + f * (y * z) := by
                intro i j
                refine ⟨a i j 0 0, a i j 1 1, a i j 2 2, a i j 0 1 + a i j 1 0, a i j 0 2 + a i j 2 0, a i j 1 2 + a i j 2 1, fun x y z => ?_⟩
                rw [ha]
                simp [Fin.sum_univ_three]
                ring
              have hev : ∀ x : Fin 3 → ℝ, MvPolynomial.eval x p = (1/12) * ∑ i, ∑ j, x i * x j * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
                intro x
                have h1 := heuler 3 3 p hp x
                have h2 := fun i => heuler 3 2 _ (hpd 3 3 p hp i) x
                have h3 : ∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) = (1/3) * ∑ j, x j * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
                  intro i
                  rw [← h2 i]
                  push_cast
                  ring
                simp only [Fin.sum_univ_three] at h1 h3 ⊢
                rw [h3 0, h3 1, h3 2] at h1
                push_cast at h1
                linarith
              choose A B C D E G hABC using hterm
              have key := fun (i j : Fin 3) (a b c d e f : ℝ) => hQQ ((1/12) * a) ((1/12) * b) ((1/12) * c) ((1/12) * d) ((1/12) * e) ((1/12) * f) (A i j) (B i j) (C i j) (D i j) (E i j) (G i j)
              have k1 := hQadd _ _ (hQadd _ _ (key 0 0 1 0 0 0 0 0) (key 0 1 0 0 0 1 0 0)) (key 0 2 0 0 0 0 1 0)
              have k2 := hQadd _ _ (hQadd _ _ (key 1 0 0 0 0 1 0 0) (key 1 1 0 1 0 0 0 0)) (key 1 2 0 0 0 0 0 1)
              have k3 := hQadd _ _ (hQadd _ _ (key 2 0 0 0 0 0 1 0) (key 2 1 0 0 0 0 0 1)) (key 2 2 0 0 1 0 0 0)
              obtain ⟨c, hc⟩ := hQadd _ _ (hQadd _ _ k1 k2) k3
              refine ⟨c, fun x y z => ?_⟩
              rw [← hc]
              simp only [hev, Fin.sum_univ_three, hABC]
              simp
              ring)
            (fun x y z => hpnn _)
          have : p = q := by
            apply MvPolynomial.funext
            intro x
            rw [hqe]
            congr 2
            ext i
            fin_cases i <;> rfl
          rw [this]
          exact hq

        refine ⟨hincl n d, ?_, ?_⟩
        · intro heq
          by_contra hcon
          push Not at hcon
          obtain ⟨hn, hd, hnd⟩ := hcon
          have hex : ∃ p ∈ nonnegativeForms n (2 * d), p ∉ sosForms n d := by
            rcases Nat.lt_or_ge d 3 with h | h
            · have hd2 : d = 2 := by omega
              subst hd2
              have hn4 : 4 ≤ n := by
                by_contra h4
                exact hnd (by omega) rfl
              exact hup 4 n 2 hn4 hcl
            · exact hup 3 n d (by omega) (hmot d h)
          obtain ⟨p, hp, hps⟩ := hex
          rw [← heq] at hp
          exact hps hp
        · intro h
          apply Set.Subset.antisymm (hincl n d)
          rcases h with h | h | ⟨rfl, rfl⟩
          · have h3 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
            rcases h3 with rfl | rfl | rfl
            · exact hn0 d
            · exact hn1 d
            · exact hn2 d
          · have h3 : d = 0 ∨ d = 1 := by omega
            rcases h3 with rfl | rfl
            · exact hd0 n
            · exact hd1 n
          · exact htern
