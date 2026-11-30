-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairParam.exists_atoms
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:37:14.125663+00:00
-- url     : https://prove2.me/submissions/a0a86f02-b0a1-4cac-a4d0-201487fea590

import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Polynomial

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem aux_inter {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (φ : M →ₗ[K] N)
    (f : Module.End K M) (f' : Module.End K N) (h : ∀ x, φ (f x) = f' (φ x)) (p : K[X]) (x : M) :
    φ (aeval f p x) = aeval f' p (φ x) := by
  have pw : ∀ (n : ℕ) (x : M), φ ((f ^ n) x) = (f' ^ n) (φ x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, pw]

theorem aux_mem (f : Module.End K V) (W : Submodule K V) (hW : ∀ x ∈ W, f x ∈ W) (p : K[X]) {w : V} (hw : w ∈ W) :
    aeval f p w ∈ W := by
  have h := aux_inter W.subtype (f.restrict hW) f (fun x => rfl) p ⟨w, hw⟩
  have h' : ((aeval (f.restrict hW) p ⟨w, hw⟩ : W) : V) = aeval f p w := h
  rw [← h']; exact (aeval (f.restrict hW) p ⟨w, hw⟩).2

theorem aux_mapQ (f : Module.End K V) (W : Submodule K V) (hW : ∀ x ∈ W, f x ∈ W) (p : K[X]) (v : V) :
    aeval (W.mapQ W f (fun x hx => hW x hx) : Module.End K (V ⧸ W)) p (W.mkQ v) = W.mkQ (aeval f p v) :=
  (aux_inter W.mkQ f (W.mapQ W f (fun x hx => hW x hx)) (fun x => rfl) p v).symm

theorem aux_deg {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (g : Module.End K M) :
    (minpoly K g).natDegree ≤ Module.finrank K M := by
  have h := minpoly.dvd K g (LinearMap.aeval_self_charpoly g)
  have := Polynomial.natDegree_le_of_dvd h (LinearMap.charpoly_monic g).ne_zero
  rwa [LinearMap.charpoly_natDegree] at this

theorem aux_mat_dvd {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) :
    M.charpoly ∣ (minpoly K M) ^ (Fintype.card n) := by
  set A : Matrix n n K[X] := Matrix.scalar n (X : K[X]) with hA
  set φ : Matrix n n K →+* Matrix n n K[X] := (C : K →+* K[X]).mapMatrix with hφ
  set B : Matrix n n K[X] := φ M with hB
  set m := minpoly K M with hm
  have hcomm : Commute A B := Matrix.scalar_commute _ (fun r => Commute.all _ _) B
  have hsum : ∀ N : ℕ, m.natDegree < N →
      ∑ k ∈ Finset.range N, (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) * B ^ k = 0 := by
    intro N hN
    have h0 : aeval M m = 0 := minpoly.aeval K M
    rw [aeval_eq_sum_range' hN] at h0
    have h1 := congrArg φ h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.smul_def, map_mul, map_pow]
    congr 1
    ext i j
    simp [hφ, Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply, apply_ite]
  have hsc : (Matrix.scalar n m : Matrix n n K[X])
      = ∑ k ∈ Finset.range (m.natDegree + 1), (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) * A ^ k := by
    conv_lhs => rw [m.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [map_mul, map_pow])
  have hdiv : (Matrix.scalar n m : Matrix n n K[X])
      = ∑ k ∈ Finset.range (m.natDegree + 1), (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) * (A ^ k - B ^ k) := by
    rw [hsc]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum _ (Nat.lt_succ_self _), sub_zero]
  have hfac : ∃ Q : Matrix n n K[X], (Matrix.scalar n m : Matrix n n K[X]) = (A - B) * Q := by
    refine ⟨∑ k ∈ Finset.range (m.natDegree + 1), (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) *
        ∑ i ∈ Finset.range k, A ^ i * B ^ (k - 1 - i), ?_⟩
    rw [hdiv, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hc : Commute (A - B) (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) :=
      (Matrix.scalar_commute _ (fun r => Commute.all _ _) _).symm
    rw [← mul_assoc, hc.eq, mul_assoc, hcomm.mul_geom_sum₂]
  obtain ⟨Q, hQ⟩ := hfac
  have hdet := congrArg Matrix.det hQ
  rw [Matrix.det_mul] at hdet
  have h1 : (Matrix.scalar n m : Matrix n n K[X]).det = m ^ Fintype.card n := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have h2 : (A - B).det = M.charpoly := by
    unfold Matrix.charpoly Matrix.charmatrix
    rfl
  rw [h1, h2] at hdet
  exact ⟨Q.det, hdet⟩

theorem aux_char_dvd [FiniteDimensional K V] (f : Module.End K V) (hs : Squarefree f.charpoly) :
    f.charpoly ∣ minpoly K f := by
  let b := Module.finBasis K V
  have h : f.charpoly ∣ (minpoly K f) ^ (Module.finrank K V) := by
    have h0 := aux_mat_dvd (LinearMap.toMatrix b b f)
    rw [LinearMap.charpoly_toMatrix, LinearMap.minpoly_toMatrix, Fintype.card_fin] at h0
    exact h0
  have hm : (minpoly K f) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral f)
  rcases Nat.eq_zero_or_pos (Module.finrank K V) with h0 | h0
  · rw [h0, pow_zero] at h
    exact h.trans (one_dvd _)
  · exact (hs.dvd_pow_iff_dvd (by omega)).mp h

theorem aux_inv_ker [FiniteDimensional K V] (f : Module.End K V) (hs : Squarefree f.charpoly) (W : Submodule K V)
    (hW : ∀ x ∈ W, f x ∈ W) : ∃ a b : K[X], a * b = f.charpoly ∧ W = LinearMap.ker (aeval f a) := by
  set fW : Module.End K W := f.restrict hW with hfW
  set fQ : Module.End K (V ⧸ W) := W.mapQ W f (fun x hx => hW x hx) with hfQ
  set a := minpoly K fW with ha
  set b := minpoly K fQ with hb
  have am : a.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral fW)
  have bm : b.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral fQ)
  have hWa : ∀ w ∈ W, aeval f a w = 0 := by
    intro w hw
    have h := aux_inter W.subtype fW f (fun x => rfl) a ⟨w, hw⟩
    rw [ha, minpoly.aeval, LinearMap.zero_apply, map_zero] at h
    exact h.symm
  have hbW : ∀ v, aeval f b v ∈ W := by
    intro v
    have h := aux_mapQ f W hW b v
    rw [← hfQ, hb, minpoly.aeval, LinearMap.zero_apply] at h
    exact (Submodule.Quotient.mk_eq_zero W).mp h.symm
  have hab : aeval f (a * b) = 0 := by
    refine LinearMap.ext (fun v => ?_)
    rw [map_mul, Module.End.mul_apply, LinearMap.zero_apply]
    exact hWa _ (hbW v)
  have hdvd : f.charpoly ∣ a * b := (aux_char_dvd f hs).trans (minpoly.dvd K f hab)
  have heq : a * b = f.charpoly := by
    have hdeg : (a * b).natDegree ≤ f.charpoly.natDegree := by
      rw [am.natDegree_mul bm, LinearMap.charpoly_natDegree]
      have h1 := aux_deg fW
      have h2 := aux_deg fQ
      have h3 := Submodule.finrank_quotient_add_finrank W
      rw [← ha] at h1
      rw [← hb] at h2
      omega
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (LinearMap.charpoly_monic f) (am.mul bm) hdvd hdeg)
  refine ⟨a, b, heq, le_antisymm (fun w hw => hWa w hw) (fun v hv => ?_)⟩
  have hcop : IsCoprime a b := by
    have : Squarefree (a * b) := by rw [heq]; exact hs
    exact ((squarefree_mul_iff.mp this).1).isCoprime
  obtain ⟨s, t, hst⟩ := hcop
  have q1 : aeval fQ a (W.mkQ v) = 0 := by
    rw [hfQ, aux_mapQ f W hW, LinearMap.mem_ker.mp hv, map_zero]
  have q2 : aeval fQ b = 0 := by rw [hb]; exact minpoly.aeval K fQ
  have h1 : aeval fQ (s * a + t * b) (W.mkQ v) = W.mkQ v := by rw [hst, map_one]; rfl
  rw [map_add, map_mul, map_mul, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, q1, q2,
    map_zero, LinearMap.zero_apply, map_zero, add_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero W).mp h1.symm

theorem aux_ker_prod [FiniteDimensional K V] (f : Module.End K V) (s : Finset K[X])
    (h : (s : Set K[X]).Pairwise (fun p q => IsCoprime p q)) :
    LinearMap.ker (aeval f (∏ p ∈ s, p)) = ⨆ p ∈ s, LinearMap.ker (aeval f p) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Module.End.one_eq_id]
  | insert a s ha ih =>
    have hs : (s : Set K[X]).Pairwise (fun p q => IsCoprime p q) :=
      h.mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    have hc : IsCoprime a (∏ p ∈ s, p) := by
      refine IsCoprime.prod_right (fun q hq => ?_)
      exact h (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hq))
        (fun e => ha (e ▸ hq))
    rw [Finset.prod_insert ha, Finset.iSup_insert, ← ih hs]
    exact (Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hc).symm

end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
theorem _root_.solution [FiniteDimensional K V] (f : Module.End K V) (hs : Squarefree f.charpoly) :
    ∃ (A : Type) (_ : Finite A) (L : A → Submodule K V), iSupIndep L ∧ (∀ i, L i ≠ ⊥) ∧
      (∀ i, ∀ x ∈ L i, f x ∈ L i) ∧
      ∀ W : Submodule K V, (∀ x ∈ W, f x ∈ W) → ∃ I : Set A, W = ⨆ i ∈ I, L i  := by
  classical
  set χ := f.charpoly with hχ
  have hχm : χ.Monic := LinearMap.charpoly_monic f
  have hχ0 : χ ≠ 0 := hχm.ne_zero
  set F : Finset K[X] := (UniqueFactorizationMonoid.normalizedFactors χ).toFinset with hF
  have hFmem : ∀ p ∈ F, Irreducible p ∧ p.Monic ∧ p ∣ χ := by
    intro p hp
    rw [hF, Multiset.mem_toFinset] at hp
    have h1 := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
    have h2 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
    have h3 := UniqueFactorizationMonoid.normalize_normalized_factor p hp
    exact ⟨h1, h3 ▸ Polynomial.monic_normalize h1.ne_zero, h2⟩
  have hcop : (F : Set K[X]).Pairwise (fun p q => IsCoprime p q) := by
    intro p hp q hq hne
    have a := hFmem p hp
    have b := hFmem q hq
    refine (a.1.coprime_iff_not_dvd).mpr (fun h => hne ?_)
    exact Polynomial.eq_of_monic_of_associated a.2.1 b.2.1 (a.1.associated_of_dvd b.1 h)
  have hne : ∀ p ∈ F, LinearMap.ker (aeval f p) ≠ ⊥ := by
    intro p hp hbot
    have a := hFmem p hp
    obtain ⟨q, hq⟩ := a.2.2
    have hmin : minpoly K f ∣ q := by
      refine minpoly.dvd K f ?_
      refine LinearMap.ext (fun v => ?_)
      have h0 : aeval f χ v = 0 := by rw [hχ, LinearMap.aeval_self_charpoly]; rfl
      rw [hq, map_mul, Module.End.mul_apply] at h0
      have : aeval f q v ∈ LinearMap.ker (aeval f p) := h0
      rw [hbot, Submodule.mem_bot] at this
      exact this
    have h2 : χ ∣ q := (aux_char_dvd f hs).trans hmin
    have hq0 : q ≠ 0 := by
      intro h; rw [h, mul_zero] at hq; exact hχ0 hq
    have h3 : p * q ∣ 1 * q := by rw [one_mul, ← hq]; exact h2
    exact a.1.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hq0).mp h3))
  refine ⟨↥F, inferInstance, fun p => LinearMap.ker (aeval f p.1), ?_, fun p => hne p.1 p.2, ?_, ?_⟩
  · intro p
    have h1 : (⨆ q, ⨆ (_ : q ≠ p), LinearMap.ker (aeval f q.1)) ≤ LinearMap.ker (aeval f (∏ q ∈ F.erase p.1, q)) := by
      rw [aux_ker_prod f _ (hcop.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))]
      refine iSup₂_le (fun q hq => ?_)
      have hm : q.1 ∈ F.erase p.1 := Finset.mem_erase.mpr ⟨fun e => hq (Subtype.ext e), q.2⟩
      exact le_iSup₂ (f := fun x (_ : x ∈ F.erase p.1) => LinearMap.ker (aeval f x)) q.1 hm
    refine Disjoint.mono_right h1 ?_
    refine Polynomial.disjoint_ker_aeval_of_isCoprime f ?_
    refine IsCoprime.prod_right (fun q hq => ?_)
    have := Finset.mem_erase.mp hq
    exact hcop (Finset.mem_coe.mpr p.2) (Finset.mem_coe.mpr this.2) (Ne.symm this.1)
  · intro p x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h := aux_inter f f f (fun _ => rfl) p.1 x
    rw [← h, hx, map_zero]
  · intro W hW
    obtain ⟨a, b, hab, hker⟩ := aux_inv_ker f hs W hW
    set G := F.filter (fun p => p ∣ a) with hG
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_mul] at hab; exact hχ0 hab.symm
    have hprodG : Associated (∏ p ∈ G, p) a := by
      have hsa : Squarefree a := by
        refine Squarefree.squarefree_of_dvd ?_ hs
        exact ⟨b, hab.symm⟩
      apply associated_of_dvd_dvd
      · refine Finset.prod_dvd_of_coprime (hcop.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) (fun p hp => ?_)
        exact (Finset.mem_filter.mp hp).2
      · have hnd : (UniqueFactorizationMonoid.normalizedFactors a).Nodup :=
          (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors ha0).mp hsa
        have e : G = (UniqueFactorizationMonoid.normalizedFactors a).toFinset := by
          ext p
          rw [hG, Finset.mem_filter]
          constructor
          · rintro ⟨hp, hpa⟩
            have h := hFmem p hp
            obtain ⟨q, hq, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd ha0 h.1 hpa
            have hqm : q.Monic := (UniqueFactorizationMonoid.normalize_normalized_factor q hq) ▸
              Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
            rw [Polynomial.eq_of_monic_of_associated h.2.1 hqm hass]; exact Multiset.mem_toFinset.mpr hq
          · intro hp'
            have hp := Multiset.mem_toFinset.mp hp'
            have hpa := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
            refine ⟨?_, hpa⟩
            show p ∈ (UniqueFactorizationMonoid.normalizedFactors χ).toFinset
            refine Multiset.mem_toFinset.mpr ?_
            have hpc : p ∣ χ := hpa.trans ⟨b, hab.symm⟩
            have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
            obtain ⟨q, hq, hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hχ0 hirr hpc
            have hqm : q.Monic := (UniqueFactorizationMonoid.normalize_normalized_factor q hq) ▸
              Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
            have hpm : p.Monic := (UniqueFactorizationMonoid.normalize_normalized_factor p hp) ▸
              Polynomial.monic_normalize hirr.ne_zero
            rw [Polynomial.eq_of_monic_of_associated hpm hqm hass]; exact hq
        have h2 : (∏ p ∈ G, p) = (UniqueFactorizationMonoid.normalizedFactors a).prod := by
          rw [e, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd, Multiset.map_id']
        rw [h2]
        exact (UniqueFactorizationMonoid.prod_normalizedFactors ha0).symm.dvd
    have hk : LinearMap.ker (aeval f a) = LinearMap.ker (aeval f (∏ p ∈ G, p)) := by
      obtain ⟨u, hu⟩ := hprodG
      rw [← hu, map_mul]
      have hunit : IsUnit (aeval f (u : K[X])) := (Units.isUnit u).map (aeval f)
      have comm : aeval f (∏ p ∈ G, p) * aeval f (u : K[X]) = aeval f (u : K[X]) * aeval f (∏ p ∈ G, p) := by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [comm]
      exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr ((Module.End.isUnit_iff _).mp hunit).1)
    refine ⟨{p : ↥F | p.1 ∣ a}, ?_⟩
    rw [hker, hk, aux_ker_prod f G (hcop.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    apply le_antisymm
    · refine iSup₂_le (fun p hp => ?_)
      have h := Finset.mem_filter.mp hp
      exact le_iSup₂ (f := fun (x : ↥F) (_ : x ∈ {p : ↥F | p.1 ∣ a}) => LinearMap.ker (aeval f x.1)) ⟨p, h.1⟩ h.2
    · refine iSup₂_le (fun p hp => ?_)
      have hm : p.1 ∈ G := Finset.mem_filter.mpr ⟨p.2, hp⟩
      exact le_iSup₂ (f := fun x (_ : x ∈ G) => LinearMap.ker (aeval f x)) p.1 hm

