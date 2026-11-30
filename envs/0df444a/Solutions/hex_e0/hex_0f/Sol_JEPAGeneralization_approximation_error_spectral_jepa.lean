-- Prove2me | solution 1 for JEPAGeneralization.approximation_error_spectral_jepa
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:12:23.605756+00:00
-- url     : https://prove2.me/submissions/847213f2-9090-4b64-926b-a04da7b008d9

import Mathlib
import Definitions.hex_c3.hex_6b.Def_JEPAGeneralization_Basic

open Finset

namespace JEPAGeneralization

theorem _root_.solution {X A : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (pX : X → ℝ) (w : X → X → A → ℝ) (hw : IsCoOccurrence pX w) (a : A) :
    (⨅ (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ), sJepaRisk pX w f g a) =
      ∑ i ∈ Finset.Ico k (Fintype.card X), singVal pX w a i ^ 2 := by
  classical
  have hnon (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ) :
      0 ≤ sJepaRisk pX w f g a :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hrank (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ) :
      ((predMat pX f g a).transpose * encMat w f a).rank ≤ k := by
    exact (Matrix.rank_mul_le_right _ _).trans (by simpa using (encMat w f a).rank_le_card_height)
  by_cases hk : Fintype.card X ≤ k
  · let e : X ↪ Fin k := (Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb hk)
    let f : X → Fin k → ℝ := fun x i => if i = e x then 1 else 0
    have inj : Function.Injective f := by
      intro x y h
      by_contra hxy
      have hne : e x ≠ e y := fun q => hxy (e.injective q)
      simpa [f, hne] using congrFun h (e x)
    let g : (Fin k → ℝ) → A → Fin k → ℝ := fun v _ i =>
      if hv : ∃ x, f x = v then
        if hi : ∃ y, e y = i then
          w hv.choose hi.choose a / (pX hv.choose * nextMarg w a hi.choose)
        else 0 else 0
    have hg (x y : X) : g (f x) a (e y) =
        w x y a / (pX x * nextMarg w a y) := by
      have hx : ∃ z, f z = f x := ⟨x,rfl⟩
      have hy : ∃ z, e z = e y := ⟨y,rfl⟩
      simp [g, hx, hy, inj hx.choose_spec, e.injective hy.choose_spec]
    have he (x y : X) : ((predMat pX f g a).transpose * encMat w f a) x y =
        normCoOcc pX w a x y := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, predMat, encMat]
      change (∑ i, Real.sqrt (pX x) * g (f x) a i *
        (Real.sqrt (nextMarg w a y) * (if i = e y then 1 else 0))) = _
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hg]
      have hp := hw.2.2.1 x
      have hq : 0 < nextMarg w a y := hw.2.2.2.2 y a
      simp only [normCoOcc, coOccMat, Real.sqrt_mul hp.le]
      field_simp
      ring_nf
      simp [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le, mul_comm]
    have hz : sJepaRisk pX w f g a = 0 := by
      simp [sJepaRisk, frobSq, Matrix.sub_apply, he]
    rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]
    refine le_antisymm ?_ (le_ciInf fun u => le_ciInf fun v => hnon u v)
    exact ((ciInf_le ⟨0, Set.forall_mem_range.mpr fun u => le_ciInf (hnon u)⟩ f).trans
      (ciInf_le ⟨0, Set.forall_mem_range.mpr (hnon f)⟩ g)).trans_eq hz
  · let M := normCoOcc pX w a
    let B := M.transpose * M
    have hp : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
    let E := Fintype.equivOfCardEq (α := Fin (Fintype.card X)) (β := X) (Fintype.card_fin _)
    have hs (i : Fin (Fintype.card X)) : singVal pX w a i ^ 2 = hp.isHermitian.eigenvalues₀ i := by
      have hl : sqSingVals pX w a = List.ofFn hp.isHermitian.eigenvalues₀ := by
        simpa [sqSingVals, B, M, RCLike.re_to_real] using hp.isHermitian.sort_roots_charpoly_eq_eigenvalues₀
      have hn := hp.eigenvalues_nonneg (E i)
      change 0 ≤ hp.isHermitian.eigenvalues₀ (E.symm (E i)) at hn
      simp only [Equiv.symm_apply_apply] at hn
      simp [singVal, hl, List.getD_eq_getElem, i.isLt, Real.sq_sqrt hn]
    by_cases hz : k = 0
    · subst k
      have htrace : frobSq M = B.trace := by
        rw [frobSq, Finset.sum_comm]
        simp [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
      have hv : ∀ f g, sJepaRisk (k := 0) pX w f g a = frobSq M := by
        intro f g
        simp [sJepaRisk, Matrix.mul_apply, M, frobSq]
      simp_rw [hv]
      simp only [ciInf_const, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
      simp_rw [hs]
      rw [htrace, hp.isHermitian.trace_eq_sum_eigenvalues]
      exact E.symm.sum_comp hp.isHermitian.eigenvalues₀
    · let L := nhdsWithin (0 : ℝ) (Set.Ioi 0)
      let j : Fin k := ⟨0, Nat.pos_of_ne_zero hz⟩
      let label (x : X) : ℝ := ((Fintype.equivFin X x).val : ℝ)
      have hi : Function.Injective label := by
        intro x y h
        apply (Fintype.equivFin X).injective
        apply Fin.ext
        dsimp [label] at h
        exact_mod_cast h
      have upper (H F : Matrix (Fin k) X ℝ) :
          (⨅ (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ), sJepaRisk pX w f g a)
          ≤ frobSq (M - H.transpose * F) := by
        let u (t : ℝ) (x : X) (i : Fin k) :=
          F i x / Real.sqrt (nextMarg w a x) + t * label x
        have avoid (c : ℝ) : ∀ᶠ t in L, t ≠ c := by
          by_cases hc : c = 0
          · subst c
            exact Filter.mem_of_superset self_mem_nhdsWithin fun _ h => ne_of_gt h
          exact eventually_ne_nhdsWithin (Ne.symm hc)
        have hinj : ∀ᶠ t in L, Function.Injective (u t) := by
          change ∀ᶠ t in L, ∀ x y, u t x = u t y → x = y
          apply Filter.eventually_all.mpr
          intro x
          apply Filter.eventually_all.mpr
          intro y
          by_cases h : x = y
          · exact Filter.Eventually.of_forall fun _ _ => h
          have hn := sub_ne_zero.mpr (hi.ne h)
          filter_upwards [avoid ((F j y / Real.sqrt (nextMarg w a y) -
            F j x / Real.sqrt (nextMarg w a x)) / (label x - label y))] with t ht huv
          apply False.elim (ht _)
          apply (eq_div_iff hn).mpr
          have he := congrFun huv j
          dsimp [u] at he
          linarith only [he]
        let R (t : ℝ) := frobSq (M - H.transpose * encMat w (u t) a)
        have hc : Continuous R := by
          unfold R frobSq
          simp only [Matrix.sub_apply, Matrix.mul_apply, encMat, u]
          fun_prop
        have h0 : encMat w (u 0) a = F := by
          ext i x
          have hq : 0 < nextMarg w a x := hw.2.2.2.2 x a
          simp [encMat, u]
          field_simp [Real.sqrt_ne_zero'.mpr hq]
        have hr : R 0 = _ := congrArg (fun V => frobSq (M - H.transpose * V)) h0
        rw [← hr]
        apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left (show L ≤ nhds 0 from nhdsWithin_le_nhds))
        filter_upwards [hinj] with t ht
        let g (v : Fin k → ℝ) (_ : A) (i : Fin k) :=
          if h : ∃ x, u t x = v then H i h.choose / Real.sqrt (pX h.choose) else 0
        have hg : predMat pX (u t) g a = H := by
          ext i x
          have hx : ∃ z, u t z = u t x := ⟨x,rfl⟩
          simp [predMat, g, hx, ht hx.choose_spec]
          field_simp [Real.sqrt_ne_zero'.mpr (hw.2.2.1 x)]
        exact ((ciInf_le ⟨0, Set.forall_mem_range.mpr fun v => le_ciInf (hnon v)⟩ (u t)).trans
          (ciInf_le ⟨0, Set.forall_mem_range.mpr (hnon (u t))⟩ g)).trans_eq (by simp [sJepaRisk, hg, R, M])
      have hn (H F : Matrix (Fin k) X ℝ) : 0 ≤ frobSq (M - H.transpose * F) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have heq : (⨅ (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ), sJepaRisk pX w f g a)
          = ⨅ (H : Matrix (Fin k) X ℝ) (F : Matrix (Fin k) X ℝ), frobSq (M - H.transpose * F) := by
        refine le_antisymm (le_ciInf fun H => le_ciInf (upper H)) ?_
        refine le_ciInf fun f => le_ciInf fun g => ?_
        exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun H => le_ciInf (hn H)⟩ (predMat pX f g a)).trans
          (ciInf_le ⟨0, Set.forall_mem_range.mpr (hn _)⟩ (encMat w f a))
      rw [heq]
      let U : Matrix X X ℝ := hp.1.eigenvectorUnitary
      have ut : U.transpose * U = 1 := by
        exact Unitary.coe_star_mul_self hp.1.eigenvectorUnitary
      have tu := mul_eq_one_comm.mp ut
      have diag : (M * U).transpose * (M * U) = Matrix.diagonal hp.1.eigenvalues := by
        have h := hp.1.conjStarAlgAut_star_eigenvectorUnitary
        simpa [Unitary.conjStarAlgAut_star_apply, U, Matrix.transpose_mul, B,
          Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      have normTrace (D : Matrix X X ℝ) : frobSq D = (D.transpose * D).trace := by
        rw [frobSq, Finset.sum_comm]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
      have rotate (D V : Matrix X X ℝ) (hV : V * V.transpose = 1) :
          frobSq D = frobSq (D * V) := by
        rw [normTrace, normTrace, Matrix.transpose_mul, Matrix.mul_assoc,
          Matrix.trace_mul_comm V.transpose, Matrix.mul_assoc, Matrix.mul_assoc, hV,
          Matrix.mul_one]
      let idx (i : Fin k) := E (Fin.castLE (by omega) i)
      let H : Matrix (Fin k) X ℝ := fun i x => (M * U) x (idx i)
      let F : Matrix (Fin k) X ℝ := fun i x => U x (idx i)
      have sel (i : Fin k) (x : X) : (F * U) i x = if idx i = x then 1 else 0 := by
        change (U.transpose * U) (idx i) x = _
        simpa only [Matrix.one_apply] using congrArg (fun V : Matrix X X ℝ => V (idx i) x) ut
      have inj : Function.Injective idx := fun _ _ h => Fin.ext (congrArg (Fin.val (n := Fintype.card X)) (E.injective h))
      have col (x y : X) : ((M - H.transpose * F) * U) x y =
          if (E.symm y).val < k then 0 else (M * U) x y := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_apply, Matrix.mul_apply (M := H.transpose)]
        simp_rw [sel, mul_ite, mul_one, mul_zero]
        by_cases hy : (E.symm y).val < k
        · let i : Fin k := ⟨(E.symm y).val, hy⟩
          have hi : idx i = y := E.apply_symm_apply y
          rw [if_pos hy, ← hi]
          simp [inj.eq_iff, H, Matrix.transpose_apply]
          exact sub_self _
        · have hn (i : Fin k) : idx i ≠ y := by
            rintro rfl
            exact hy (by simpa [idx] using i.isLt)
          simp [hy, hn]
      have cost : frobSq (M - H.transpose * F) =
          ∑ i ∈ Finset.Ico k (Fintype.card X), singVal pX w a i ^ 2 := by
        rw [rotate _ U tu, frobSq, Finset.sum_comm]
        simp_rw [col]
        have hc (y : X) : (∑ x, (if (E.symm y).val < k then 0 else (M * U) x y)^2) =
            if (E.symm y).val < k then 0 else hp.1.eigenvalues y := by
          split_ifs
          · simp
          · simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, sq] using congrArg (fun V : Matrix X X ℝ => V y y) diag
        simp_rw [hc]
        rw [← E.sum_comp]
        simp only [Equiv.symm_apply_apply]
        change (∑ i : Fin (Fintype.card X), if i.val < k then 0 else hp.1.eigenvalues₀ (E.symm (E i))) = _
        simp only [Equiv.symm_apply_apply, ← hs]
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 0 else singVal pX w a i ^ 2)]
        have he (i : ℕ) : (if i < k then 0 else singVal pX w a i ^ 2) = (if k ≤ i then singVal pX w a i ^ 2 else 0) := by split_ifs <;> first | rfl | omega
        simp_rw [he]
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp [Finset.mem_Ico]
        omega
      apply le_antisymm
      · exact ((ciInf_le ⟨0, Set.forall_mem_range.mpr fun H => le_ciInf (hn H)⟩ H).trans
          (ciInf_le ⟨0, Set.forall_mem_range.mpr (hn H)⟩ F)).trans_eq cost
      · refine le_ciInf fun G => le_ciInf fun T => ?_
        let S := T.transpose * T
        have hS : S.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self T
        let V : Matrix X X ℝ := hS.1.eigenvectorUnitary
        let d := hS.1.eigenvalues
        have vt : V.transpose * V = 1 := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
        have tv := mul_eq_one_comm.mp vt
        have dv : (T * V).transpose * (T * V) = Matrix.diagonal d := by
          simpa [Unitary.conjStarAlgAut_star_apply, V, S, d, Matrix.transpose_mul, Matrix.mul_assoc,
            Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
            hS.1.conjStarAlgAut_star_eigenvectorUnitary
        let s := Finset.univ.filter (fun y => d y ≠ 0)
        have rankS : s.card ≤ k := by
          change (Finset.univ.filter (fun y => d y ≠ 0)).card ≤ k
          rw [← Fintype.card_subtype, ← Matrix.rank_diagonal, ← dv]
          exact (Matrix.rank_mul_le_right _ _).trans (by simpa using (T * V).rank_le_card_height)
        have nullcol (y : X) (hy : y ∉ s) (i : Fin k) : (T * V) i y = 0 := by
          have hz : d y = 0 := by simpa [s] using hy
          have hh := congrArg (fun Z : Matrix X X ℝ => Z y y) dv
          change (∑ j, (T * V) j y * (T * V) j y) = Matrix.diagonal d y y at hh
          rw [Matrix.diagonal_apply_eq, hz] at hh
          have hi := Finset.single_le_sum (f := fun j => (T * V) j y * (T * V) j y)
            (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
          nlinarith only [hi, hh, sq_nonneg ((T * V) i y)]
        let C := U.transpose * V
        have ct : C.transpose * C = 1 := by
          simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U, tu, Matrix.one_mul, vt]
        have tc := mul_eq_one_comm.mp ct
        let m (x : X) := ∑ y ∈ s, C x y ^ 2
        have row (x : X) : ∑ y, C x y ^ 2 = 1 := by
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
            congrArg (fun Z : Matrix X X ℝ => Z x x) tc
        have column (y : X) : ∑ x, C x y ^ 2 = 1 := by
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
            congrArg (fun Z : Matrix X X ℝ => Z y y) ct
        have mass : ∑ x, m x ≤ (k : ℝ) := by
          simp_rw [m]
          rw [Finset.sum_comm]
          simp [column, Nat.cast_le.mpr rankS]
        have m0 x : 0 ≤ m x := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have m1 x : m x ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg (C x y)).trans_eq (row x)
        let lam := hp.1.eigenvalues
        let top := Finset.univ.map ⟨idx, inj⟩
        have mem (x : X) : x ∈ top ↔ (E.symm x).val < k := by
          constructor
          · intro h
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
            simpa [idx] using i.isLt
          · intro h
            exact Finset.mem_map.mpr ⟨⟨_, h⟩, Finset.mem_univ _, E.apply_symm_apply x⟩
        let cut : Fin (Fintype.card X) := ⟨k, by omega⟩
        let b := hp.1.eigenvalues₀ cut
        have hb : 0 ≤ b := by simpa [b, Matrix.IsHermitian.eigenvalues, E] using hp.eigenvalues_nonneg (E cut)
        have point (x : X) : (lam x - b) * m x ≤ if x ∈ top then lam x - b else 0 := by
          by_cases h : x ∈ top
          · rw [if_pos h]
            have hle : E.symm x ≤ cut := Nat.le_of_lt (mem x |>.mp h)
            exact mul_le_of_le_one_right (sub_nonneg.mpr (hp.1.eigenvalues₀_antitone hle)) (m1 x)
          · rw [if_neg h]
            have hle : cut ≤ E.symm x := Nat.le_of_not_gt (fun q => h ((mem x).mpr q))
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hp.1.eigenvalues₀_antitone hle)) (m0 x)
        have topBound : ∑ x, lam x * m x ≤ ∑ x ∈ top, lam x := by
          have hh := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hh
          have card : top.card = k := by simp [top]
          rw [card] at hh
          linarith [mul_le_mul_of_nonneg_left mass hb]
        have colEnergy (y : X) : ∑ x, (M * V) x y ^ 2 = ∑ x, lam x * C x y ^ 2 := by
          have uv : U * C = V := by rw [← Matrix.mul_assoc, tu, Matrix.one_mul]
          have hh : (M * V).transpose * (M * V) = C.transpose * Matrix.diagonal lam * C := by
            conv_lhs => rw [← uv, ← Matrix.mul_assoc, Matrix.transpose_mul]
            rw [← diag]
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          have e := congrArg (fun Z : Matrix X X ℝ => Z y y) hh
          change (∑ x, (M * V) x y * (M * V) x y) = ∑ x, (C.transpose * Matrix.diagonal lam) y x * C x y at e
          simp only [← sq] at e
          rw [e]
          apply Finset.sum_congr rfl
          intro x _
          rw [Matrix.mul_diagonal, Matrix.transpose_apply]
          ring
        let D := M - G.transpose * T
        have discarded (x y : X) (hy : y ∉ s) : (D * V) x y = (M * V) x y := by
          simp only [D, Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_apply, Matrix.mul_apply (M := G.transpose),
            nullcol y hy, mul_zero, Finset.sum_const_zero, sub_zero]
        have lower : frobSq M - ∑ x, lam x * m x ≤ frobSq D := by
          rw [rotate D V tv, rotate M V tv, frobSq, frobSq, Finset.sum_comm (f := fun x y => (M * V) x y ^ 2),
            Finset.sum_comm (f := fun x y => (D * V) x y ^ 2)]
          have captured : ∑ x, lam x * m x = ∑ y ∈ s, ∑ x, (M * V) x y ^ 2 := by
            simp_rw [colEnergy, m, Finset.mul_sum]
            exact Finset.sum_comm
          rw [captured, ← Finset.sum_sdiff_eq_sub (Finset.subset_univ s)]
          refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ \ s) fun y => Finset.sum_nonneg fun x _ => sq_nonneg ((D * V) x y))
          apply Finset.sum_le_sum
          intro y hy
          simp only [fun x => discarded x y (Finset.mem_sdiff.mp hy).2, le_refl]
        have allEnergy : frobSq M = ∑ i ∈ Finset.range (Fintype.card X), singVal pX w a i ^ 2 := by
          rw [normTrace, hp.1.trace_eq_sum_eigenvalues, ← Fin.sum_univ_eq_sum_range]
          simp_rw [hs]
          exact E.symm.sum_comp _
        have topEnergy : ∑ x ∈ top, lam x = ∑ i ∈ Finset.range k, singVal pX w a i ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp only [top, Finset.sum_map]
          apply Finset.sum_congr rfl
          intro i _
          change lam (idx i) = singVal pX w a (Fin.castLE (show k ≤ Fintype.card X by omega) i).val ^ 2
          rw [hs]
          simp [lam, idx, Matrix.IsHermitian.eigenvalues, E]
        rw [Finset.sum_Ico_eq_sub _ (by omega), ← allEnergy, ← topEnergy]
        exact (sub_le_sub_left topBound _).trans lower

end JEPAGeneralization
