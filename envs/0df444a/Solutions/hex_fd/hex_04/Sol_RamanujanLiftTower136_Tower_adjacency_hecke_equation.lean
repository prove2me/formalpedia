-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.adjacency_hecke_equation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:37:34.244062+00:00
-- url     : https://prove2.me/submissions/fd34d244-39c0-456b-87c0-33c6151a2462
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_2a.hex_5a.Def_RLT136_LibF
import Theorems.hex_c7.hex_ee.Thm_RamanujanLiftTower136_Tower_level_zero_class_number_one
import Theorems.hex_80.hex_b1.Thm_RamanujanLiftTower136_Tower_labels_normalized
import Theorems.hex_69.hex_68.Thm_RamanujanLiftTower136_Tower_balanced_generator_arithmetic

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

def Jl (p : ℕ) [Fact p.Prime] (I : Set D) (t : Option (ZMod p)) : Set D :=
  {x | x ∈ I ∧ ∃ N : Matrix (Fin 2) (Fin 2) (ZMod p), NG.rho p x = NG.Mt t * N}

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma pa_nrd_one : nrd (1 : D) = 1 := by simp [nrd]

lemma pa_nrd_unit_ne (z : Dˣ) : nrd (z : D) ≠ 0 := by
  intro h
  have := nrd_mul'' (z : D) ((z⁻¹ : Dˣ) : D)
  rw [Units.mul_inv, h, zero_mul, pa_nrd_one] at this
  exact one_ne_zero this

lemma pa_mulLeft_injective (z : Dˣ) : Function.Injective (fun a : D => (z : D) * a) :=
  (Units.isUnit z).mul_right_injective

lemma pa_image_inv (z : Dˣ) (S : Set D) :
    (fun a => ((z⁻¹ : Dˣ) : D) * a) '' ((fun a => (z : D) * a) '' S) = S := by
  rw [LC.lc1_image_mul, Units.inv_mul]; simp

lemma pa_lp_mulLeft (A : Set D) (z : Dˣ) (J : Set D) (h : locallyPrincipal A J) :
    locallyPrincipal A ((fun a => (z : D) * a) '' J) := by
  obtain ⟨⟨hfull, hr⟩, hloc⟩ := h
  refine ⟨⟨LC.lc1_fullLattice_mulLeft z J hfull, ?_⟩, fun R => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ a ha
    exact ⟨i * a, hr i hi a ha, by simp [mul_assoc]⟩
  · obtain ⟨x, hx⟩ := hloc R
    refine ⟨LC.locU R z * x, ?_⟩
    rw [LC.completed_mulLeft, hx, LC.lc1_image_mul]; rfl

lemma pa_lp_mulLeft_iff (A : Set D) (z : Dˣ) (J : Set D) :
    locallyPrincipal A ((fun a => (z : D) * a) '' J) ↔ locallyPrincipal A J := by
  refine ⟨fun h => ?_, pa_lp_mulLeft A z J⟩
  have := pa_lp_mulLeft A z⁻¹ _ h
  rwa [pa_image_inv] at this

lemma pa_completed_mulLeft_iff (z : Dˣ) (I J : Set D) (R : Place) :
    completed ((fun a => (z : D) * a) '' J) R = completed ((fun a => (z : D) * a) '' I) R ↔
      completed J R = completed I R := by
  rw [LC.completed_mulLeft, LC.completed_mulLeft]
  exact (Set.image_injective.2 (Units.isUnit (LC.locU R z)).mul_right_injective).eq_iff

lemma pa_idealNorm_mulLeft (z : Dˣ) (S : Set D) :
    idealNorm ((fun a => (z : D) * a) '' S) = Submodule.span OF {nrd (z : D)} * idealNorm S := by
  unfold idealNorm
  rw [Submodule.span_mul_span, Set.singleton_mul, Set.image_image, Set.image_image]
  simp only [nrd_mul'']

lemma pa_span_cancel (c : F) (hc : c ≠ 0) (X Y : Submodule OF F) :
    Submodule.span OF {c} * X = Submodule.span OF {c} * Y ↔ X = Y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg (fun T => Submodule.span OF {c⁻¹} * T) h
  simp only [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
    inv_mul_cancel₀ hc, ← Submodule.one_eq_span, one_mul] at this
  exact this

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain Topology
open scoped Quaternion

lemma pa_normalized_sub (n : ℕ) (I : Set D) (hI : LC.normalized n I) : I ⊆ levelOrder 0 := by
  intro x hx
  apply LC.mem_of_local _ (levelOrder_isOrder 0).1
  intro R
  have hxI : localize R x ∈ completed I R := subset_closure ⟨x, hx, rfl⟩
  by_cases hR : R.asIdeal = Q
  · obtain ⟨u, hu, v, hv, huv, himg⟩ := hI.2.2 R hR
    have h1 : e1 hR (localize R x) ∈ e1 hR '' completed I R := ⟨_, hxI, rfl⟩
    rw [himg] at h1
    obtain ⟨a, ha, he⟩ := h1
    have h2 : e1 hR (localize R x) ∈ LamN 0 := by
      rw [← he]; exact LC.lamN_mul 0 hu (LC.lamN_mono n ha)
    rw [← e1_image_level hR 0] at h2
    obtain ⟨q, hq, hqe⟩ := h2
    rwa [(e1 hR).injective hqe] at hq
  · rw [hI.2.1 R hR, completed_level_eq n R hR, ← completed_level_eq 0 R hR] at hxI
    exact hxI

lemma pa_nrd_int (n : ℕ) (I : Set D) (hI : LC.normalized n I) {x : D} (hx : x ∈ I) :
    ∃ k : OF, (k : F) = nrd x := by
  have h := pa_normalized_sub n I hI hx
  rw [← NG.base_eq_level] at h
  exact NG.E0_nrd h

noncomputable def pa_lnrd (R : Place) (q : LocalD R) : LocalField R :=
  q.re ^ 2 + q.imI ^ 2 + 3 * q.imJ ^ 2 + 3 * q.imK ^ 2

lemma pa_continuous_lnrd (R : Place) : Continuous (pa_lnrd R) := by
  unfold pa_lnrd
  have h0 := continuous_re_local (R := R)
  have h1 := continuous_imI_local (R := R)
  have h2 := continuous_imJ_local (R := R)
  have h3 := continuous_imK_local (R := R)
  fun_prop

lemma pa_lnrd_localize (R : Place) (x : D) :
    pa_lnrd R (localize R x) = algebraMap F (LocalField R) (nrd x) := by
  simp [pa_lnrd, localize, nrd, map_ofNat]

lemma pa_lnrd_one (R : Place) : pa_lnrd R 1 = 1 := by simp [pa_lnrd]

lemma pa_exists_v_one (R : Place) (S : Set D) (h1 : (1 : LocalD R) ∈ completed S R) :
    ∃ y ∈ S, Valued.v (algebraMap F (LocalField R) (nrd y)) = 1 := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot R.ne_bot
  set a : LocalField R := algebraMap F (LocalField R) (r : F) with ha
  have hrF : (r : F) ≠ 0 := fun h => hr0 ((NumberField.RingOfIntegers.coe_eq_zero_iff).1 h)
  have ha0 : a ≠ 0 := by
    rw [ha]; exact (map_ne_zero _).2 hrF
  have hva : Valued.v a < 1 := by
    rw [ha, vF_alg, LC.lch_v_coe]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem R r).2 hr
  have hU : IsOpen (pa_lnrd R ⁻¹' {t : LocalField R | Valued.v (t - 1) ≤ Valued.v a}) :=
    (isOpen_le R a ha0 1).preimage (pa_continuous_lnrd R)
  have h1U : (1 : LocalD R) ∈ pa_lnrd R ⁻¹' {t : LocalField R | Valued.v (t - 1) ≤ Valued.v a} := by
    simp [pa_lnrd_one]
  obtain ⟨_, hqU, ⟨y, hy, rfl⟩⟩ := mem_closure_iff.1 h1 _ hU h1U
  refine ⟨y, hy, ?_⟩
  simp only [Set.mem_preimage, Set.mem_setOf_eq, pa_lnrd_localize] at hqU
  set t := algebraMap F (LocalField R) (nrd y)
  have hlt : Valued.v (t - 1) < Valued.v (1 : LocalField R) := by
    rw [map_one]; exact lt_of_le_of_lt hqU hva
  have := Valuation.map_add_eq_of_lt_left (Valued.v) hlt
  rw [add_sub_cancel] at this
  rw [this, map_one]

lemma pa_exists_norm_one_Q (n : ℕ) (I : Set D) (hI : LC.normalized n I) (R : Place) (hR : R.asIdeal = Q) :
    ∃ y ∈ I, ‖embedDyadic (nrd y)‖ = 1 := by
  obtain ⟨u, hu, v, hv, huv, himg⟩ := hI.2.2 R hR
  have humem : u ∈ e1 hR '' completed I R := by
    rw [himg]; exact ⟨1, LC.one_mem_lamN n, mul_one u⟩
  obtain ⟨q, hq, hqu⟩ := humem
  let g : LocalD R → ℚ_[2] := fun w => (e1 hR w).det
  have hg : Continuous g := (continuous_e1 hR).matrix_det
  have hU : IsOpen (g ⁻¹' Metric.ball u.det 1) := Metric.isOpen_ball.preimage hg
  have hqU : q ∈ g ⁻¹' Metric.ball u.det 1 := by
    simp only [Set.mem_preimage, g, hqu, Metric.mem_ball, dist_self]; norm_num
  obtain ⟨_, hyU, ⟨y, hy, rfl⟩⟩ := mem_closure_iff.1 hq _ hU hqU
  refine ⟨y, hy, ?_⟩
  simp only [Set.mem_preimage, g, e1_localize, det_psi, Metric.mem_ball, dist_eq_norm] at hyU
  have hd : ‖u.det‖ = 1 := LC.det_unit hu hv huv
  have e : embedDyadic (nrd y) = u.det + (embedDyadic (nrd y) - u.det) := by ring
  rw [e, Padic.add_eq_max_of_ne (by rw [hd]; exact (ne_of_lt hyU).symm), hd]
  exact max_eq_left hyU.le

lemma pa_not_mem_Q (k : OF) (h : ‖embedDyadic (k : F)‖ = 1) : k ∉ Q := by
  intro hk
  rw [Q_eq_span, Ideal.mem_span_singleton'] at hk
  obtain ⟨a, rfl⟩ := hk
  push_cast at h
  rw [embed_mul, norm_mul, norm_ed_eta] at h
  have := norm_ed_le a
  have h0 := norm_nonneg (embedDyadic (a : F))
  linarith

lemma pa_exists_unit_place (n : ℕ) (I : Set D) (hI : LC.normalized n I) (R : Place) :
    ∃ y ∈ I, ∃ k : OF, (k : F) = nrd y ∧ k ∉ R.asIdeal := by
  by_cases hR : R.asIdeal = Q
  · obtain ⟨y, hy, hn⟩ := pa_exists_norm_one_Q n I hI R hR
    obtain ⟨k, hk⟩ := pa_nrd_int n I hI hy
    refine ⟨y, hy, k, hk, ?_⟩
    rw [hR]; exact pa_not_mem_Q k (hk ▸ hn)
  · have h1 : (1 : LocalD R) ∈ completed I R := by
      rw [hI.2.1 R hR]; exact LC.one_mem_completed _ (levelOrder_isOrder n) R
    obtain ⟨y, hy, hv⟩ := pa_exists_v_one R I h1
    obtain ⟨k, hk⟩ := pa_nrd_int n I hI hy
    refine ⟨y, hy, k, hk, ?_⟩
    rw [← hk, vF_alg, LC.lch_v_coe] at hv
    exact HeightOneSpectrum.intValuation_eq_one_iff.1 hv

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

theorem neighbor_mulLeft (p n : ℕ) (z : Dˣ) (I J : Set D) :
    primeNeighbor p (levelOrder n) ((fun a => (z : D) * a) '' I) ((fun a => (z : D) * a) '' J) ↔
      primeNeighbor p (levelOrder n) I J := by
  unfold primeNeighbor
  refine and_congr (pa_lp_mulLeft_iff _ _ _) (and_congr
    (Set.image_subset_image_iff (pa_mulLeft_injective z)) (and_congr
      (forall_congr' fun R => imp_congr_right fun _ => pa_completed_mulLeft_iff z I J R) ?_))
  rw [pa_idealNorm_mulLeft, pa_idealNorm_mulLeft,
    show idealAsModule (P p) * (Submodule.span OF {nrd (z : D)} * idealNorm I) =
      Submodule.span OF {nrd (z : D)} * (idealAsModule (P p) * idealNorm I) from mul_left_comm _ _ _]
  exact pa_span_cancel _ (pa_nrd_unit_ne z) _ _

theorem idealNorm_normalized (n : ℕ) (I : Set D) (hI : LC.normalized n I) :
    idealNorm I = 1 := by
  apply le_antisymm
  · rw [idealNorm, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := pa_nrd_int n I hI hx
    exact Submodule.mem_one.2 ⟨k, hk⟩
  · let 𝔞 : Ideal OF := (idealNorm I).comap (Algebra.linearMap OF F)
    have htop : 𝔞 = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal 𝔞 hne
      have hbot : m ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField hm (NumberField.RingOfIntegers.not_isField F)
      let R : Place := ⟨m, hm.isPrime, hbot⟩
      obtain ⟨y, hy, k, hk, hkR⟩ := pa_exists_unit_place n I hI R
      apply hkR
      apply hle
      show Algebra.linearMap OF F k ∈ idealNorm I
      rw [Algebra.linearMap_apply]
      show (k : F) ∈ idealNorm I
      rw [hk]; exact Submodule.subset_span ⟨y, hy, rfl⟩
    have h1 : (1 : OF) ∈ 𝔞 := htop ▸ Submodule.mem_top
    rw [Submodule.one_le]
    simpa [𝔞] using h1

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain Topology
open scoped Quaternion

lemma pb_sub_base (n : ℕ) (I : Set D) (hI : LC.normalized n I) : I ⊆ levelOrder 0 := by
  intro x hx
  apply LC.mem_of_local _ (levelOrder_isOrder 0).1
  intro R
  by_cases hR : R.asIdeal = Q
  · obtain ⟨u, hu, v, hv, huv, hIu⟩ := hI.2.2 R hR
    have h1 : e1 hR (localize R x) ∈ e1 hR '' completed I R :=
      ⟨_, subset_closure ⟨x, hx, rfl⟩, rfl⟩
    rw [hIu] at h1
    obtain ⟨m, hm, hme⟩ := h1
    have hL : e1 hR (localize R x) ∈ LamN 0 := by
      rw [← hme]; exact LC.lc2_LamN_mul R hR hu (LC.lc2_LamN_sub n hm)
    rw [← e1_image_level hR 0] at hL
    obtain ⟨y, hy, hye⟩ := hL
    rwa [(e1 hR).injective hye] at hy
  · have h1 : localize R x ∈ completed I R := subset_closure ⟨x, hx, rfl⟩
    rw [hI.2.1 R hR, completed_level_eq n R hR, ← completed_level_eq 0 R hR] at h1
    exact h1

lemma pb_lamN_scale (n : ℕ) {a : Matrix (Fin 2) (Fin 2) ℚ_[2]} (ha : a ∈ LamN 0) :
    (2 : ℚ_[2]) ^ n • a ∈ LamN n := by
  obtain ⟨h1, h2, h3⟩ := ha
  have hn : ∀ z : ℚ_[2], ‖(2 : ℚ_[2]) ^ n * z‖ = (1/2 : ℝ) ^ n * ‖z‖ := fun z => by
    rw [norm_mul, norm_pow, norm_two_Q2K]
  have hle : (1/2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, hn]
    calc (1/2 : ℝ) ^ n * ‖a i j‖ ≤ 1 * 1 := by
          gcongr; exact h1 i j
      _ = 1 := by ring
  · rw [Matrix.smul_apply, smul_eq_mul, hn, pow_succ]
    simp only [zero_add, pow_one] at h2
    gcongr
  · rw [Matrix.smul_apply, smul_eq_mul, hn]
    calc (1/2 : ℝ) ^ n * ‖a 1 0‖ ≤ 1 * (1/2) := by gcongr
      _ = 1/2 := by ring

lemma pb_psi_pow (n : ℕ) (x : D) : psi ((2 : F) ^ n • x) = (2 : ℚ_[2]) ^ n • psi x := by
  rw [psi_smul, ← edHom_apply, map_pow, map_ofNat]

lemma pb_pow_mem (n : ℕ) (I : Set D) (hI : LC.normalized n I) (x : D) (hx : x ∈ levelOrder 0) :
    (2 : F) ^ n • x ∈ I := by
  apply LC.mem_of_local _ hI.1.1.1
  intro R
  by_cases hR : R.asIdeal = Q
  · obtain ⟨u, hu, v, hv, huv, hIu⟩ := hI.2.2 R hR
    have hpsi : psi x ∈ LamN 0 := by
      rw [← e1_image_level hR 0]; exact ⟨_, subset_closure ⟨x, hx, rfl⟩, e1_localize hR x⟩
    have hm := pb_lamN_scale n (LC.lc2_LamN_mul R hR hv hpsi)
    have h1 : e1 hR (localize R ((2 : F) ^ n • x)) ∈ e1 hR '' completed I R := by
      rw [hIu]; refine ⟨_, hm, ?_⟩
      show u * ((2 : ℚ_[2]) ^ n • (v * psi x)) = _
      rw [e1_localize, pb_psi_pow, mul_smul_comm, ← mul_assoc, huv, one_mul]
    obtain ⟨y, hy, hye⟩ := h1
    rwa [(e1 hR).injective hye] at hy
  · rw [hI.2.1 R hR, completed_level_eq n R hR]
    refine subset_closure ⟨_, ?_, rfl⟩
    have h := orderLattice.smul_mem ((2 : OF) ^ n) (levelOrder_sub_O 0 hx)
    rw [smul_OF_D''] at h
    simpa using h

lemma pb_two_ne (p : ℕ) [Fact p.Prime] (hp : admissible p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 h2
  have h17 := hp.2
  subst this; norm_num at h17

lemma pb_redP_two_pow (p n : ℕ) [Fact p.Prime] (hp : admissible p) :
    redP p hp ((2 : OF) ^ n) ≠ 0 := by
  rw [map_pow, map_ofNat]; exact pow_ne_zero _ (pb_two_ne p hp)

lemma pb_P_ne_Q (p : ℕ) [Fact p.Prime] (hp : admissible p) : P p ≠ Q := by
  intro h
  have h2 : (2 : OF) ∈ Q := Ideal.subset_span (Or.inl (by simp))
  rw [← h, NG.P_eq_ker p hp, RingHom.mem_ker, map_ofNat] at h2
  exact pb_two_ne p hp h2

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain Topology NG
open scoped Quaternion

lemma pb_level_sub (n : ℕ) {x : D} (hx : x ∈ levelOrder n) : x ∈ levelOrder 0 := by
  obtain ⟨hO, ⟨b, hb⟩, hc⟩ := hx
  refine ⟨hO, ⟨2 ^ n * b, ?_⟩, hc⟩
  rw [hb]; push_cast
  have h2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
  rw [h2]; ring

lemma pb_rho_zero (p : ℕ) [Fact p.Prime] (hp : admissible p) : NG.rho p 0 = 0 := by
  have h := NG.rho_add p hp 0 0 baseLattice.zero_mem baseLattice.zero_mem
  rw [add_zero] at h
  simpa using h.symm

section jl
variable (p n : ℕ) [Fact p.Prime] (hp : admissible p) (I : Set D) (hI : LC.normalized n I)
  (t : Option (ZMod p))

include hI in
lemma pb_I_add {x y : D} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I := by
  obtain ⟨L, hL, -, -⟩ := hI.1.1.1; rw [← hL] at hx hy ⊢; exact L.add_mem hx hy

include hI in
lemma pb_I_smul (c : OF) {x : D} (hx : x ∈ I) : (c : F) • x ∈ I := by
  obtain ⟨L, hL, -, -⟩ := hI.1.1.1; rw [← hL] at hx ⊢; rw [← smul_OF_D'']; exact L.smul_mem c hx

include hI in
lemma pb_I_zero : (0 : D) ∈ I := by
  obtain ⟨L, hL, -, -⟩ := hI.1.1.1; rw [← hL]; exact L.zero_mem

include hI in
lemma pb_I_base {x : D} (hx : x ∈ I) : x ∈ baseLattice := by
  rw [← SetLike.mem_coe, base_eq_level]; exact pb_sub_base n I hI hx

include hp hI in
lemma pb_Jl_add {x y : D} (hx : x ∈ Jl p I t) (hy : y ∈ Jl p I t) : x + y ∈ Jl p I t := by
  obtain ⟨hxI, N1, hN1⟩ := hx
  obtain ⟨hyI, N2, hN2⟩ := hy
  refine ⟨pb_I_add n I hI hxI hyI, N1 + N2, ?_⟩
  rw [NG.rho_add p hp _ _ (pb_I_base n I hI hxI) (pb_I_base n I hI hyI), hN1, hN2, Matrix.mul_add]

include hp hI in
lemma pb_Jl_smul (c : OF) {x : D} (hx : x ∈ Jl p I t) : (c : F) • x ∈ Jl p I t := by
  obtain ⟨hxI, N, hN⟩ := hx
  refine ⟨pb_I_smul n I hI c hxI, redP p hp c • N, ?_⟩
  rw [NG.rho_smul p hp c x (pb_I_base n I hI hxI), hN, Matrix.mul_smul]

include hp hI in
lemma pb_Jl_zero : (0 : D) ∈ Jl p I t :=
  ⟨pb_I_zero n I hI, 0, by rw [pb_rho_zero p hp, Matrix.mul_zero]⟩

def pb_JlS : Submodule OF D where
  carrier := Jl p I t
  add_mem' := fun hx hy => pb_Jl_add p n hp I hI t hx hy
  zero_mem' := pb_Jl_zero p n hp I hI t
  smul_mem' := fun c x hx => by
    show c • x ∈ Jl p I t
    rw [smul_OF_D'']; exact pb_Jl_smul p n hp I hI t c hx

lemma pb_JlS_coe : ((pb_JlS p n hp I hI t : Submodule OF D) : Set D) = Jl p I t := rfl

include hp hI in
lemma pb_Jl_mulRight {x a : D} (hx : x ∈ Jl p I t) (ha : a ∈ levelOrder n) : x * a ∈ Jl p I t := by
  obtain ⟨hxI, N, hN⟩ := hx
  have haE : a ∈ baseLattice := by
    rw [← SetLike.mem_coe, base_eq_level]; exact pb_level_sub n ha
  refine ⟨hI.1.1.2 x hxI a ha, N * NG.rho p a, ?_⟩
  rw [NG.rho_mul p hp _ _ (pb_I_base n I hI hxI) haE, hN, Matrix.mul_assoc]

include hp hI in
lemma pb_pi_mem (πO : OF) (hP : P p = Ideal.span {πO}) {y : D} (hy : y ∈ I) :
    (πO : F) • y ∈ Jl p I t := by
  refine ⟨pb_I_smul n I hI πO hy, 0, ?_⟩
  rw [NG.rho_smul p hp πO y (pb_I_base n I hI hy), NG.redP_pi p hp πO hP, zero_smul, Matrix.mul_zero]

include hp hI in
lemma pb_Jl_full (πO : OF) (hP : P p = Ideal.span {πO}) : fullLattice (Jl p I t) := by
  have hπ0 : πO ≠ 0 := NG.piO_ne_zero p hp πO hP
  have hπF : (πO : F) ≠ 0 := by exact_mod_cast hπ0
  obtain ⟨L, hL, hfg, hspan⟩ := hI.1.1.1
  refine ⟨pb_JlS p n hp I hI t, rfl, ?_, ?_⟩
  · have : IsNoetherian OF L := isNoetherian_of_fg_of_noetherian L hfg
    refine Submodule.FG.of_le_of_isNoetherian (T := L) ?_
    intro x hx; rw [← SetLike.mem_coe, hL]; exact hx.1
  · rw [eq_top_iff, ← hspan]
    apply Submodule.span_le.2
    intro y hy
    have : y = (πO : F)⁻¹ • ((πO : F) • y) := by rw [smul_smul, inv_mul_cancel₀ hπF, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (pb_pi_mem p n hp I hI t πO hP hy))

include hp hI in
lemma pb_away (πO : OF) (hP : P p = Ideal.span {πO}) (R : Place) (hR : R.asIdeal ≠ P p) :
    completed (Jl p I t) R = completed I R := by
  have hπ0 : πO ≠ 0 := NG.piO_ne_zero p hp πO hP
  have hπF : (πO : F) ≠ 0 := by exact_mod_cast hπ0
  apply Set.Subset.antisymm
  · exact closure_mono (Set.image_mono fun x hx => hx.1)
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨y, hy, rfl⟩
    have : y = (πO : F)⁻¹ • ((πO : F) • y) := by rw [smul_smul, inv_mul_cancel₀ hπF, one_smul]
    rw [this]
    exact NG.ngd_inv_mem (pb_JlS p n hp I hI t) R πO
      (NG.piR p hp (πO : F) πO rfl hP R hR) _ (pb_pi_mem p n hp I hI t πO hP hy)

end jl

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain Topology NG
open scoped Quaternion

section jl2
variable (p n : ℕ) [Fact p.Prime] (hp : admissible p) (I : Set D) (hI : LC.normalized n I)
  (t : Option (ZMod p))

include hp in

lemma pb_key (πO : OF) (hP : P p = Ideal.span {πO}) :
    ∃ g ∈ baseLattice, ∃ w : OF, NG.rho p g = NG.Mt t ∧ w ∉ P p ∧ nrd g = (πO : F) * (w : F) := by
  have hred : redP p hp πO = 0 := NG.redP_pi p hp πO hP
  have kerP : ∀ z : OF, z ∈ P p ↔ redP p hp z = 0 := fun z => by rw [NG.P_eq_ker p hp]; rfl
  obtain ⟨g0, hg0, hrg0⟩ := NG.rho_surj p hp (NG.Mt t)
  obtain ⟨N, hN⟩ := NG.exists_trace_Mt t
  obtain ⟨f, hf, hrf⟩ := NG.rho_surj p hp N
  obtain ⟨n0, hn0⟩ := E0_nrd hg0
  have hn0P : n0 ∈ P p := by
    rw [kerP, ← NG.det_rho p hp g0 hg0 n0 hn0, hrg0, NG.det_Mt]
  obtain ⟨w0, hw0⟩ := (NG.mem_P_iff_dvd p πO hP n0).1 hn0P
  by_cases hw0P : w0 ∈ P p
  · obtain ⟨t1, ht1⟩ := E0_trd (E0_mul hg0 hf)
    obtain ⟨nf, hnf⟩ := E0_nrd hf
    have hcf := E0_smul πO (E0_conj hf)
    refine ⟨g0 + (πO : F) • conjugate f, baseLattice.add_mem hg0 hcf, w0 + t1 + πO * nf, ?_, ?_, ?_⟩
    · rw [NG.rho_add p hp _ _ hg0 hcf, NG.rho_smul p hp πO _ (E0_conj hf), hred, zero_smul, add_zero, hrg0]
    · intro hmem
      rw [kerP] at hmem hw0P
      have h3 : redP p hp t1 = 1 := by
        rw [← NG.trace_rho p hp _ (E0_mul hg0 hf) t1 ht1, NG.rho_mul p hp _ _ hg0 hf, hrg0, hrf, hN]
      rw [map_add, map_add, map_mul, hw0P, h3, hred] at hmem
      simp at hmem
    · rw [nrd_add_NG, conj_smul_NG, conj_conj, mul_smul_comm, trd_smul_NG, nrd_smul_NG, nrd_conj,
        ← hn0, hw0, ← ht1, ← hnf]
      push_cast; ring
  · exact ⟨g0, hg0, w0, hrg0, hw0P, by rw [← hn0, hw0]; push_cast; ring⟩

include hp hI in
lemma pb_exists_g (πO : OF) (hP : P p = Ideal.span {πO}) :
    ∃ g ∈ Jl p I t, ∃ w : OF, w ∉ P p ∧ nrd g = (πO : F) * (w : F) := by
  obtain ⟨g', hg', w', hrg, hwP, hng⟩ := pb_key p hp t πO hP
  have hg'0 : g' ∈ levelOrder 0 := by rw [← base_eq_level]; exact hg'
  have hcF : (((2 : OF) ^ n : OF) : F) = (2 : F) ^ n := by push_cast; rfl
  have hgI : (((2 : OF) ^ n : OF) : F) • g' ∈ I := by rw [hcF]; exact pb_pow_mem n I hI g' hg'0
  refine ⟨(((2 : OF) ^ n : OF) : F) • g', ⟨hgI, redP p hp ((2 : OF) ^ n) • 1, ?_⟩,
    (2 : OF) ^ n * (2 : OF) ^ n * w', ?_, ?_⟩
  · rw [NG.rho_smul p hp _ _ hg', hrg, Matrix.mul_smul, Matrix.mul_one]
  · intro hmem
    have hpr := NG.P_prime p hp
    have h2 : (2 : OF) ^ n ∉ P p := by
      rw [NG.P_eq_ker p hp, RingHom.mem_ker]; exact pb_redP_two_pow p n hp
    rcases hpr.mem_or_mem hmem with h | h
    · rcases hpr.mem_or_mem h with h' | h' <;> exact h2 h'
    · exact hwP h
  · rw [nrd_smul_NG, hng]; push_cast; ring

include hp hI in
lemma pb_atP (πO : OF) (hP : P p = Ideal.span {πO}) (R : Place) (hR : R.asIdeal = P p) :
    ∃ x : (LocalD R)ˣ, completed (Jl p I t) R =
      (fun a => (x : LocalD R) * a) '' completed (levelOrder n) R := by
  obtain ⟨g, hg, w, hwP, hng⟩ := pb_exists_g p n hp I hI t πO hP
  have hπ0 : πO ≠ 0 := NG.piO_ne_zero p hp πO hP
  have hπF : (πO : F) ≠ 0 := by exact_mod_cast hπ0
  have hw0 : w ≠ 0 := by rintro rfl; exact hwP (P p).zero_mem
  have hwF : (w : F) ≠ 0 := by exact_mod_cast hw0
  have hn0 : nrd g ≠ 0 := by rw [hng]; exact mul_ne_zero hπF hwF
  set ginv : D := (nrd g)⁻¹ • conjugate g with hginv
  have h1 : g * ginv = 1 := by
    rw [hginv, mul_smul_comm, ngd_mul_conj, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have h2 : ginv * g = 1 := by
    rw [hginv, smul_mul_assoc, ngd_conj_mul, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  let x : (LocalD R)ˣ := ⟨localize R g, localize R ginv,
    by rw [← localize_mul, h1, localize_one], by rw [← localize_mul, h2, localize_one]⟩
  refine ⟨x, ?_⟩
  have hQ : R.asIdeal ≠ Q := hR ▸ pb_P_ne_Q p hp
  have hcomp : completed (levelOrder n) R = completed (baseLattice : Set D) R := by
    rw [completed_level_eq n R hQ, base_eq_level, completed_level_eq 0 R hQ]
  have himg : (fun a => (x : LocalD R) * a) '' completed (levelOrder n) R =
      (fun a => ((x⁻¹ : (LocalD R)ˣ) : LocalD R) * a) ⁻¹' completed (levelOrder n) R := by
    refine congrFun (Set.image_eq_preimage_of_inverse ?_ ?_) _
    · intro a; simp [← mul_assoc]
    · intro a; simp [← mul_assoc]
  have hgI := hg.1
  have hgE : g ∈ baseLattice := pb_I_base n I hI hgI
  obtain ⟨Ng, hNg⟩ := hg.2
  apply Set.Subset.antisymm
  · apply closure_minimal _ (by rw [himg]; exact isClosed_closure.preimage (ngd_mulLeft R _))
    rintro _ ⟨y, hy, rfl⟩
    rw [himg, Set.mem_preimage]
    show localize R ginv * localize R y ∈ _
    rw [← localize_mul]
    obtain ⟨hyI, Ny, hNy⟩ := hy
    have hyE : y ∈ baseLattice := pb_I_base n I hI hyI
    have h0 : NG.rho p (conjugate g * y) = 0 := by
      rw [NG.rho_mul p hp _ _ (E0_conj hgE) hyE, NG.rho_conj p hp, hNg, hNy,
        Matrix.adjugate_mul_distrib]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.adjugate (NG.Mt t)), Matrix.adjugate_mul, NG.det_Mt]
      simp
    obtain ⟨e, he, hce⟩ := NG.rho_ker p hp _ (E0_mul (E0_conj hgE) hyE) h0 πO hP
    have he1 : ginv * y = (w : F)⁻¹ • e := by
      rw [hginv, smul_mul_assoc, hce, smul_smul, hng]
      congr 1
      field_simp
    rw [he1, hcomp]
    exact ngd_inv_mem baseLattice R w (hR ▸ hwP) e he
  · rintro _ ⟨z, hz, rfl⟩
    have := image_closure_subset_closure_image (f := fun a => (x : LocalD R) * a)
      (s := localize R '' levelOrder n) (ngd_mulLeft R _) ⟨z, hz, rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨g * e, pb_Jl_mulRight p n hp I hI t hg he, localize_mul R g e⟩

include hp hI in
lemma pb_norm (πO : OF) (hP : P p = Ideal.span {πO}) :
    idealNorm (Jl p I t) = idealAsModule (P p) * idealNorm I := by
  rw [idealNorm_normalized n I hI, mul_one]
  have kerP : ∀ z : OF, z ∈ P p ↔ redP p hp z = 0 := fun z => by rw [NG.P_eq_ker p hp]; rfl
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨x, ⟨hxI, N, hN⟩, rfl⟩
    have hxE := pb_I_base n I hI hxI
    obtain ⟨m, hm⟩ := E0_nrd hxE
    have hmP : m ∈ P p := by
      rw [kerP, ← NG.det_rho p hp x hxE m hm, hN, Matrix.det_mul, NG.det_Mt, zero_mul]
    rw [← hm]
    exact Submodule.subset_span ⟨m, hmP, rfl⟩
  · set S := idealNorm (Jl p I t) with hS
    obtain ⟨g, hg, w, hwP, hng⟩ := pb_exists_g p n hp I hI t πO hP
    have h1 : (πO : F) * (w : F) ∈ S := hng ▸ Submodule.subset_span ⟨g, hg, rfl⟩
    have h1I : (1 : F) ∈ idealNorm I := by
      rw [idealNorm_normalized n I hI]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
    have h2 : (πO : F) ^ 2 ∈ S := by
      have hle : Submodule.map (LinearMap.mulLeft OF ((πO : F) ^ 2)) (idealNorm I) ≤ S := by
        rw [idealNorm, Submodule.map_span]
        apply Submodule.span_le.2
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨(πO : F) • y, pb_pi_mem p n hp I hI t πO hP hy, ?_⟩
        rw [nrd_smul_NG, LinearMap.mulLeft_apply]
      have := hle (Submodule.mem_map_of_mem h1I)
      simpa using this
    have hmax : (P p).IsMaximal := (NG.P_prime p hp).isMaximal (P_ne_bot p hp)
    obtain ⟨s, i, hi, hti⟩ := hmax.exists_inv hwP
    obtain ⟨k, rfl⟩ := (NG.mem_P_iff_dvd p πO hP i).1 hi
    have hπS : (πO : F) ∈ S := by
      have key : (πO : F) = s • ((πO : F) * (w : F)) + k • (πO : F) ^ 2 := by
        show (πO : F) = (s : F) * ((πO : F) * (w : F)) + (k : F) * (πO : F) ^ 2
        have := congrArg (fun z : OF => (z : F)) hti
        push_cast at this
        linear_combination (-(πO : F)) * this
      rw [key]; exact S.add_mem (S.smul_mem s h1) (S.smul_mem k h2)
    apply Submodule.span_le.2
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨k', rfl⟩ := (NG.mem_P_iff_dvd p πO hP a).1 ha
    have := S.smul_mem k' hπS
    have e : algebraMap OF F (πO * k') = k' • (πO : F) := by
      show ((πO * k' : OF) : F) = (k' : F) * (πO : F)
      push_cast; ring
    rw [SetLike.mem_coe, e]; exact this

end jl2

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

theorem pb_Jl_neighbor (p n : ℕ) [Fact p.Prime] (hp : admissible p) (I : Set D) (hI : LC.normalized n I)
    (t : Option (ZMod p)) : primeNeighbor p (levelOrder n) I (Jl p I t) := by
  obtain ⟨πO, -, hP, -⟩ := prime_gen p hp
  refine ⟨⟨⟨pb_Jl_full p n hp I hI t πO hP, fun x hx a ha => pb_Jl_mulRight p n hp I hI t hx ha⟩,
    fun R => ?_⟩, fun x hx => hx.1, pb_away p n hp I hI t πO hP, pb_norm p n hp I hI t πO hP⟩
  by_cases hR : R.asIdeal = P p
  · exact pb_atP p n hp I hI t πO hP R hR
  · obtain ⟨x, hx⟩ := hI.1.2 R
    exact ⟨x, by rw [pb_away p n hp I hI t πO hP R hR, hx]⟩

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma pc_sub_base (n : ℕ) (I : Set D) (hI : LC.normalized n I) : I ⊆ (baseLattice : Set D) := by
  intro x hx
  rw [NG.base_eq_level]
  apply LC.mem_of_local _ (levelOrder_isOrder 0).1
  intro R
  have hxI : localize R x ∈ completed I R := subset_closure ⟨x, hx, rfl⟩
  by_cases hR : R.asIdeal = Q
  · obtain ⟨u, hu, v, hv, huv, hIu⟩ := hI.2.2 R hR
    have h1 : e1 hR (localize R x) ∈ (fun a => u * a) '' LamN n := by
      rw [← hIu]; exact ⟨_, hxI, rfl⟩
    obtain ⟨m, hm, hme⟩ := h1
    have hL : e1 hR (localize R x) ∈ LamN 0 := by
      rw [← hme]; exact LC.lc2_LamN_mul R hR hu (LC.lc2_LamN_sub n hm)
    rw [← e1_image_level hR 0] at hL
    obtain ⟨y, hy, hye⟩ := hL
    rwa [(e1 hR).injective hye] at hy
  · rw [hI.2.1 R hR, completed_level_eq n R hR, ← completed_level_eq 0 R hR] at hxI
    exact hxI

lemma pc_two_coe (n : ℕ) : (((2 : OF) ^ n : OF) : F) = (2 : F) ^ n := by
  push_cast; rfl

lemma pc_two_pow (n : ℕ) (e : D) (he : e ∈ baseLattice) : ((2 : F) ^ n) • e ∈ levelOrder n := by
  have h0 : e ∈ levelOrder 0 := NG.base_eq_level ▸ he
  obtain ⟨hO, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h0
  have hed : embedDyadic ((2 : F) ^ n) = (2 : ℚ_[2]) ^ n := by
    rw [← edHom_apply, map_pow, map_ofNat]
  refine ⟨?_, ⟨b, ?_⟩, ⟨2 ^ n * c, ?_⟩⟩
  · rw [← pc_two_coe, ← smul_OF_D'']; exact orderLattice.smul_mem _ hO
  · rw [psi_smul, hed, Matrix.smul_apply, hb, smul_eq_mul]; ring
  · have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [psi_smul, hed, Matrix.smul_apply, hc, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow, h2c]
    ring

lemma pc_rho_level (p : ℕ) [Fact p.Prime] (hp : admissible p) (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ e ∈ levelOrder n, e ∈ baseLattice ∧ NG.rho p e = M := by
  obtain ⟨x, hx, hxM⟩ := NG.rho_surj p hp (((2 : ZMod p) ^ n)⁻¹ • M)
  have h2 : (2 : ZMod p) ^ n ≠ 0 := pow_ne_zero _ (NG.two_ne p hp)
  refine ⟨(2 : F) ^ n • x, pc_two_pow n x hx, ?_, ?_⟩
  · rw [← pc_two_coe]; exact NG.E0_smul _ hx
  · rw [← pc_two_coe, NG.rho_smul p hp _ _ hx, map_pow, map_ofNat, hxM, smul_smul,
      mul_inv_cancel₀ h2, one_smul]

lemma pc_nrd_mem (p n : ℕ) (I J : Set D) (hI : LC.normalized n I)
    (hJ : primeNeighbor p (levelOrder n) I J) (y : D) (hy : y ∈ J) :
    ∃ a ∈ P p, (a : F) = nrd y := by
  have : nrd y ∈ idealNorm J := Submodule.subset_span ⟨y, hy, rfl⟩
  rw [hJ.2.2.2, idealNorm_normalized n I hI, mul_one] at this
  exact NG.idealAsModule_mem _ _ this

lemma pc_det_zero (p n : ℕ) [Fact p.Prime] (hp : admissible p) (I J : Set D)
    (hI : LC.normalized n I) (hJ : primeNeighbor p (levelOrder n) I J) (y : D) (hy : y ∈ J) :
    (NG.rho p y).det = 0 := by
  obtain ⟨a, ha, hae⟩ := pc_nrd_mem p n I J hI hJ y hy
  rw [NG.det_rho p hp y (pc_sub_base n I hI (hJ.2.1 hy)) a hae]
  rw [NG.P_eq_ker p hp] at ha; exact ha

lemma pc_exists_good (p n : ℕ) (hp : admissible p) (I J : Set D)
    (hI : LC.normalized n I) (hJ : primeNeighbor p (levelOrder n) I J) (πO : OF)
    (hP : P p = Ideal.span {πO}) :
    ∃ y ∈ J, ∃ w : OF, nrd y = (πO : F) * (w : F) ∧ w ∉ P p := by
  by_contra hcon
  push_neg at hcon
  let S : Submodule OF F := Submodule.span OF {(((πO * πO : OF)) : F)}
  have hle : idealNorm J ≤ S := by
    apply Submodule.span_le.2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hae⟩ := pc_nrd_mem p n I J hI hJ y hy
    obtain ⟨w, rfl⟩ := (NG.mem_P_iff_dvd p πO hP a).1 ha
    have hw := hcon y hy w (by rw [← hae]; push_cast; rfl)
    obtain ⟨k, rfl⟩ := (NG.mem_P_iff_dvd p πO hP w).1 hw
    rw [← hae]
    refine Submodule.mem_span_singleton.2 ⟨k, ?_⟩
    rw [Algebra.smul_def]
    show (k : F) * ((πO * πO : OF) : F) = ((πO * (πO * k) : OF) : F)
    push_cast; ring
  have hπmem : (πO : F) ∈ idealNorm J := by
    rw [hJ.2.2.2, idealNorm_normalized n I hI, mul_one]
    exact Submodule.subset_span ⟨πO, hP ▸ Ideal.mem_span_singleton_self _, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hπmem)
  have hc' : πO * (c * πO) = πO * 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [mul_one, ← hc, Algebra.smul_def]
    show _ = (c : F) * ((πO * πO : OF) : F)
    push_cast; ring
  have hc1 := mul_left_cancel₀ (NG.piO_ne_zero p hp πO hP) hc'
  exact NG.piO_not_unit p hp πO hP ⟨⟨πO, c, by rw [mul_comm]; exact hc1, hc1⟩, rfl⟩

lemma pc_rho_ne (p : ℕ) [Fact p.Prime] (hp : admissible p) (πO : OF) (hP : P p = Ideal.span {πO})
    (y : D) (hy : y ∈ baseLattice) (w : OF) (hw : nrd y = (πO : F) * (w : F)) (hwP : w ∉ P p) :
    NG.rho p y ≠ 0 := by
  intro h0
  obtain ⟨e, he, rfl⟩ := NG.rho_ker p hp y hy h0 πO hP
  obtain ⟨m, hm⟩ := NG.E0_nrd he
  rw [NG.nrd_smul_NG, ← hm] at hw
  have hπ0 : (πO : F) ≠ 0 := NG.ngd_coe_ne πO (NG.piO_ne_zero p hp πO hP)
  have hw' : (w : F) = (πO : F) * (m : F) := by
    have : (πO : F) * ((πO : F) * m) = (πO : F) * w := by rw [← hw]; ring
    exact (mul_left_cancel₀ hπ0 this).symm
  apply hwP
  rw [NG.mem_P_iff_dvd p πO hP]
  exact ⟨m, NumberField.RingOfIntegers.ext (by rw [hw']; push_cast; rfl)⟩

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical

section mat
variable {K : Type*} [Field K]

lemma pc_key (M0 M : Matrix (Fin 2) (Fin 2) K) (hM0 : M0 ≠ 0)
    (h : ∀ A B : Matrix (Fin 2) (Fin 2) K, (M0 * A + M * B).det = 0) :
    ∃ N, M = NG.Mt (NG.lineIdx M0) * N := by
  have e00 := h !![1, 0; 0, 0] !![0, 1; 0, 0]
  have e01 := h !![1, 0; 0, 0] !![0, 0; 0, 1]
  have e10 := h !![0, 0; 1, 0] !![0, 1; 0, 0]
  have e11 := h !![0, 0; 1, 0] !![0, 0; 0, 1]
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  unfold NG.lineIdx
  by_cases ha : M0 0 0 = 0
  · by_cases hb : M0 0 1 = 0
    · simp only [ha, hb, ne_eq, not_true_eq_false, if_false]
      have hc : M0 1 0 ≠ 0 ∨ M0 1 1 ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply hM0
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hcon.1, hcon.2]
      have h0 : M 0 0 = 0 ∧ M 0 1 = 0 := by
        rcases hc with hc | hc
        · exact ⟨NG.cancel_left hc (by linear_combination -e00 + M 1 0 * ha),
            NG.cancel_left hc (by linear_combination -e01 + M 1 1 * ha)⟩
        · exact ⟨NG.cancel_left hc (by linear_combination -e10 + M 1 0 * hb),
            NG.cancel_left hc (by linear_combination -e11 + M 1 1 * hb)⟩
      refine ⟨!![M 1 0, M 1 1; 0, 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [NG.Mt, Matrix.mul_apply, Fin.sum_univ_two, h0.1, h0.2]
    · simp only [ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, if_false, if_true]
      refine ⟨!![M 0 0, M 0 1; 0, 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [NG.Mt, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp; linear_combination e10
      · field_simp; linear_combination e11
  · simp only [ha, ne_eq, not_false_eq_true, if_true]
    refine ⟨!![M 0 0, M 0 1; 0, 0], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [NG.Mt, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; linear_combination e00
    · field_simp; linear_combination e01
end mat
end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma pc_two_notin (p : ℕ) [Fact p.Prime] (hp : admissible p) (n : ℕ) : (2 : OF) ^ n ∉ P p := by
  intro h
  have h2 : (2 : OF) ∈ P p := (NG.P_prime p hp).mem_of_pow_mem n h
  rw [NG.P_eq_ker p hp, RingHom.mem_ker, map_ofNat] at h2
  exact NG.two_ne p hp h2

theorem pc_neighbor_is_Jl (p n : ℕ) [Fact p.Prime] (hp : admissible p) (I J : Set D)
    (hI : LC.normalized n I) (hJ : primeNeighbor p (levelOrder n) I J) :
    ∃ t : Option (ZMod p), J = Jl p I t := by
  obtain ⟨-, hprin, -⟩ := balanced_arith p hp
  obtain ⟨πO, -, hP⟩ := NG.pi_gen p _ hprin
  have hIE := pc_sub_base n I hI
  have hJE : ∀ y ∈ J, y ∈ baseLattice := fun y hy => hIE (hJ.2.1 hy)
  obtain ⟨⟨⟨L, hL, -, -⟩, hJmul⟩, -⟩ := hJ.1
  have hJadd : ∀ x ∈ J, ∀ y ∈ J, x + y ∈ J := by
    intro x hx y hy
    rw [← hL] at hx hy ⊢; exact L.add_mem hx hy
  obtain ⟨y0, hy0, w, hw, hwP⟩ := pc_exists_good p n hp I J hI hJ πO hP
  have hr0 : NG.rho p y0 ≠ 0 := pc_rho_ne p hp πO hP y0 (hJE y0 hy0) w hw hwP
  have hsub : ∀ y ∈ J, ∃ N, NG.rho p y = NG.Mt (NG.lineIdx (NG.rho p y0)) * N := by
    intro y hy
    apply pc_key _ _ hr0
    intro A B
    obtain ⟨a, haL, haE, hρa⟩ := pc_rho_level p hp n A
    obtain ⟨b, hbL, hbE, hρb⟩ := pc_rho_level p hp n B
    have hmem : y0 * a + y * b ∈ J := hJadd _ (hJmul _ hy0 _ haL) _ (hJmul _ hy _ hbL)
    have := pc_det_zero p n hp I J hI hJ _ hmem
    rwa [NG.rho_add p hp _ _ (NG.E0_mul (hJE _ hy0) haE) (NG.E0_mul (hJE _ hy) hbE),
      NG.rho_mul p hp _ _ (hJE _ hy0) haE, NG.rho_mul p hp _ _ (hJE _ hy) hbE, hρa, hρb] at this
  refine ⟨NG.lineIdx (NG.rho p y0), Set.Subset.antisymm (fun y hy => ⟨hJ.2.1 hy, hsub y hy⟩) ?_⟩
  rintro x ⟨hxI, N', hN'⟩
  obtain ⟨N0, hN0⟩ := hsub y0 hy0
  have hxE := hIE hxI
  have hy0E := hJE y0 hy0
  have hcx : conjugate y0 * x ∈ baseLattice := NG.E0_mul (NG.E0_conj hy0E) hxE
  have hrc : NG.rho p (conjugate y0 * x) = 0 := by
    rw [NG.rho_mul p hp _ _ (NG.E0_conj hy0E) hxE, NG.rho_conj p hp, hN0, hN', Matrix.adjugate_mul_distrib]
    rw [show N0.adjugate * (NG.Mt (NG.lineIdx (NG.rho p y0))).adjugate *
        (NG.Mt (NG.lineIdx (NG.rho p y0)) * N') = N0.adjugate *
        ((NG.Mt (NG.lineIdx (NG.rho p y0))).adjugate * NG.Mt (NG.lineIdx (NG.rho p y0))) * N' by
        simp only [Matrix.mul_assoc]]
    rw [Matrix.adjugate_mul, NG.det_Mt, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨e, he, hee⟩ := NG.rho_ker p hp _ hcx hrc πO hP
  have hπ0 : (πO : F) ≠ 0 := NG.ngd_coe_ne πO (NG.piO_ne_zero p hp πO hP)
  have hwx : (w : F) • x = y0 * e := by
    have h1 : y0 * (conjugate y0 * x) = nrd y0 • x := by
      rw [← mul_assoc, NG.mul_conj_NG, smul_mul_assoc, one_mul]
    rw [hee, hw, mul_smul_comm, mul_smul] at h1
    have h2 := congrArg (fun z : D => (πO : F)⁻¹ • z) h1
    simp only [smul_smul, inv_mul_cancel₀ hπ0, one_smul] at h2
    rw [← mul_assoc, inv_mul_cancel₀ hπ0, one_mul] at h2
    exact h2.symm
  set c : OF := (2 : OF) ^ n * w with hcdef
  have hcP : c ∉ P p := fun h =>
    ((NG.P_prime p hp).mem_or_mem h).elim (pc_two_notin p hp n) hwP
  have hc0 : c ≠ 0 := fun h => hcP (h ▸ (P p).zero_mem)
  have hcx' : (c : F) • x ∈ J := by
    have : (c : F) • x = y0 * ((2 : F) ^ n • e) := by
      rw [mul_smul_comm, ← hwx, ← mul_smul, hcdef]
      push_cast; rfl
    rw [this]; exact hJmul _ hy0 _ (pc_two_pow n e he)
  apply LC.mem_of_local J hJ.1.1.1 x
  intro R
  by_cases hR : R.asIdeal = P p
  · have hcx'' : (c : F) • x ∈ L := by rw [← SetLike.mem_coe, hL]; exact hcx'
    have := NG.ngd_inv_mem L R c (hR ▸ hcP) ((c : F) • x) hcx''
    rwa [smul_smul, inv_mul_cancel₀ (NG.ngd_coe_ne c hc0), one_smul, hL] at this
  · rw [hJ.2.2.1 R hR]; exact subset_closure ⟨x, hxI, rfl⟩

theorem pc_Jl_injective (p n : ℕ) [Fact p.Prime] (hp : admissible p) (I : Set D) (hI : LC.normalized n I)
    (t t' : Option (ZMod p)) (h : Jl p I t = Jl p I t') : t = t' := by
  obtain ⟨-, hprin, -⟩ := balanced_arith p hp
  obtain ⟨πO, -, hP⟩ := NG.pi_gen p _ hprin
  have hN := pb_Jl_neighbor p n hp I hI t
  obtain ⟨y0, hy0, w, hw, hwP⟩ := pc_exists_good p n hp I _ hI hN πO hP
  have hy0' : y0 ∈ Jl p I t' := h ▸ hy0
  obtain ⟨hy0I, N, hN1⟩ := hy0
  obtain ⟨-, N', hN2⟩ := hy0'
  have hr0 : NG.rho p y0 ≠ 0 := pc_rho_ne p hp πO hP y0 (pc_sub_base n I hI hy0I) w hw hwP
  have h1 := NG.lineIdx_Mt_mul t N (hN1 ▸ hr0)
  have h2 := NG.lineIdx_Mt_mul t' N' (hN2 ▸ hr0)
  rw [← hN1] at h1
  rw [← hN2] at h2
  rw [← h1, ← h2]

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.PN
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma image_inv_image (z : Dˣ) (S : Set D) :
    (fun a => ((z⁻¹ : Dˣ) : D) * a) '' ((fun a => (z : D) * a) '' S) = S := by
  rw [Set.image_image]; simp [← mul_assoc]

lemma image_image_inv (z : Dˣ) (S : Set D) :
    (fun a => (z : D) * a) '' ((fun a => ((z⁻¹ : Dˣ) : D) * a) '' S) = S := by
  rw [Set.image_image]; simp [← mul_assoc]

lemma count_normalized (p n : ℕ) [Fact p.Prime] (hp : admissible p) (I : Set D)
    (hI : LC.normalized n I) :
    {J : Set D | primeNeighbor p (levelOrder n) I J}.Finite ∧
    Nat.card {J : Set D // primeNeighbor p (levelOrder n) I J} = p+1 := by
  let f : Option (ZMod p) → {J : Set D // primeNeighbor p (levelOrder n) I J} :=
    fun t => ⟨Jl p I t, pb_Jl_neighbor p n hp I hI t⟩
  have hf : Function.Bijective f := by
    refine ⟨fun t t' h => pc_Jl_injective p n hp I hI t t' (congrArg Subtype.val h), ?_⟩
    rintro ⟨J, hJ⟩
    obtain ⟨t, rfl⟩ := pc_neighbor_is_Jl p n hp I J hI hJ
    exact ⟨t, rfl⟩
  have hcard : Nat.card {J : Set D // primeNeighbor p (levelOrder n) I J} = p + 1 := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_option,
      ZMod.card]
  refine ⟨?_, hcard⟩
  have : Finite {J : Set D // primeNeighbor p (levelOrder n) I J} :=
    Finite.of_surjective f hf.2
  exact Set.finite_coe_iff.mp this

theorem prime_neighbor_count_PN (p n : ℕ) (hp : admissible p)
    (hcl : Nat.card (ClassSet (levelOrder 0)) = 1) (I : Set D)
    (hI : locallyPrincipal (levelOrder n) I) :
    {J : Set D | primeNeighbor p (levelOrder n) I J}.Finite ∧
    Nat.card {J : Set D // primeNeighbor p (levelOrder n) I J} = p+1 := by
  haveI : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨z, hz⟩ := LC.normalize n hcl I hI
  obtain ⟨hfin, hcard⟩ := count_normalized p n hp _ hz

  let g : {J : Set D // primeNeighbor p (levelOrder n) I J} →
      {J : Set D // primeNeighbor p (levelOrder n) ((fun a => (z : D) * a) '' I) J} :=
    fun J => ⟨(fun a => (z : D) * a) '' J.1, (neighbor_mulLeft p n z I J.1).2 J.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro J J' h
      have h1 := congrArg (fun S => (fun a => ((z⁻¹ : Dˣ) : D) * a) '' S) (congrArg Subtype.val h)
      simp only [g, image_inv_image] at h1
      exact Subtype.ext h1
    · rintro ⟨J, hJ⟩
      refine ⟨⟨(fun a => ((z⁻¹ : Dˣ) : D) * a) '' J, ?_⟩, Subtype.ext (image_image_inv z J)⟩
      rw [← neighbor_mulLeft p n z, image_image_inv]; exact hJ
  refine ⟨?_, by rw [Nat.card_congr (Equiv.ofBijective g hg), hcard]⟩
  have : Finite {J : Set D // primeNeighbor p (levelOrder n) ((fun a => (z : D) * a) '' I) J} :=
    hfin.to_subtype
  have : Finite {J : Set D // primeNeighbor p (levelOrder n) I J} := Finite.of_injective g hg.1
  exact Set.finite_coe_iff.mp this

end RamanujanLiftTower136.Tower.PN

namespace RamanujanLiftTower136.Tower.AH
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma aq_val_close (n : ℕ) (z : ℤ_[2]) :
    ‖(((PadicInt.toZModPow n z).val : ℕ) : ℚ_[2]) - (z : ℚ_[2])‖ ≤ (1/2 : ℝ)^n := by
  have h : (((PadicInt.toZModPow n z).val : ℕ) : ℤ_[2]) - z ∈
      RingHom.ker (PadicInt.toZModPow n : ℤ_[2] →+* _) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def] at h
  push_cast at h
  have hp : (2:ℝ) ^ (-(n:ℤ)) = (1/2:ℝ)^n := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [← hp]; exact h

lemma aq_norm_add_small {a b : ℚ_[2]} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a + b‖ = 1 := by
  rw [Padic.add_eq_max_of_ne (by rw [ha]; exact (ne_of_lt hb).symm), ha]
  exact max_eq_left hb.le

lemma aq_norm_A_unit (P : LC.M2) (hP : IntN P) (hC : ‖P 1 0‖ ≤ 1/2)
    (hd : ‖P.det‖ = 1) : ‖P 0 0‖ = 1 := by
  by_contra hne
  have hlt : ‖P 0 0‖ < 1 := lt_of_le_of_ne (hP 0 0) hne
  have h1 : ‖P 0 0 * P 1 1‖ ≤ 1/2 := LC.lc3_mul_le' (LC.lc3_norm_le_half _ hlt) (hP 1 1)
  have h2 : ‖P 0 1 * P 1 0‖ ≤ 1/2 := LC.lc3_mul_le (hP 0 1) hC
  have := LC.lc3_na_sub h1 h2
  rw [← Matrix.det_fin_two] at this
  linarith

lemma aq_psi_conj_adj (x : D) (hd : (psi x).det ≠ 0) :
    psi (conjugate x) = (psi x).adjugate := by
  have h1 := psi_mul_conj x
  rw [← det_psi] at h1
  have h2 := Matrix.mul_adjugate (psi x)
  have h3 : (psi x).adjugate * (psi x * psi (conjugate x)) =
      (psi x).adjugate * (psi x * (psi x).adjugate) := by rw [h1, h2]
  rw [← mul_assoc, ← mul_assoc, Matrix.adjugate_mul] at h3
  simp only [Matrix.smul_mul, one_mul] at h3
  exact smul_right_injective _ hd h3

lemma aq_inv_mem (n : ℕ) (M : LC.M2) (hM : M ∈ LamN n) (hd : ‖M.det‖ = 1) :
    (M.det)⁻¹ • M.adjugate ∈ LamN n ∧ M * ((M.det)⁻¹ • M.adjugate) = 1 := by
  have hd0 : M.det ≠ 0 := by intro h; rw [h, _root_.norm_zero] at hd; exact zero_ne_one hd
  obtain ⟨h1, h2, h3⟩ := hM
  have hi : ‖(M.det)⁻¹‖ = 1 := by rw [norm_inv, hd, inv_one]
  refine ⟨⟨fun i j => ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hi, one_mul, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [h1]
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hi, one_mul, Matrix.adjugate_fin_two]
    simpa using h2
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hi, one_mul, Matrix.adjugate_fin_two]
    simpa using h3
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hd0, one_smul]

lemma aq_M_mem (n : ℕ) (P : LC.M2) (hP : IntN P) (hC : ‖P 1 0‖ ≤ 1/2)
    (hd : ‖P.det‖ = 1) (t f : ℕ)
    (hf : ‖(f : ℚ_[2]) - (P 1 1 * t - P 0 1 / 2) / (P 0 0 - 2 * P 1 0 * t)‖ ≤ (1/2 : ℝ)^n) :
    LC.translationInv t * P * translation f ∈ LamN n := by
  have hA := aq_norm_A_unit P hP hC hd
  have ht := LC.norm_natCast_le t
  have hfn := LC.norm_natCast_le f
  have h2 : ‖(2:ℚ_[2])‖ = 1/2 := by rw [norm_two_Q2]; norm_num
  have hsmall : ‖-(2 * P 1 0 * t)‖ < 1 := by
    rw [_root_.norm_neg, norm_mul, norm_mul, h2]
    nlinarith [norm_nonneg (P 1 0), norm_nonneg (t : ℚ_[2])]
  have hDn : ‖P 0 0 - 2 * P 1 0 * t‖ = 1 := by
    rw [sub_eq_add_neg]; exact aq_norm_add_small hA hsmall
  have hDn0 : P 0 0 - 2 * P 1 0 * t ≠ 0 := by
    intro h; rw [h, _root_.norm_zero] at hDn; exact zero_ne_one hDn
  have e : ∀ i j, (LC.translationInv t * P * translation f) i j =
      ![![P 0 0 - 2 * t * P 1 0, 2 * f * P 0 0 + P 0 1 - 2 * t * (2 * f * P 1 0 + P 1 1)],
        ![P 1 0, 2 * f * P 1 0 + P 1 1]] i j := by
    intro i j
    rw [Matrix.eta_fin_two P]
    fin_cases i <;> fin_cases j <;>
      simp [LC.translationInv, translation] <;> ring
  have e01 : 2 * (f:ℚ_[2]) * P 0 0 + P 0 1 - 2 * t * (2 * f * P 1 0 + P 1 1) =
      2 * (P 0 0 - 2 * P 1 0 * t) *
        ((f : ℚ_[2]) - (P 1 1 * t - P 0 1 / 2) / (P 0 0 - 2 * P 1 0 * t)) := by
    rw [mul_sub, mul_assoc 2 _ (_ / _), mul_div_cancel₀ _ hDn0]; ring
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [e]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [sub_eq_add_neg, show 2 * (t:ℚ_[2]) * P 1 0 = 2 * P 1 0 * t by ring]
      exact (aq_norm_add_small hA hsmall).le
    · rw [e01, norm_mul, norm_mul, h2, hDn]
      have : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [norm_nonneg ((f : ℚ_[2]) - (P 1 1 * t - P 0 1 / 2) / (P 0 0 - 2 * P 1 0 * t))]
    · exact hP 1 0
    · apply na_le _ (hP 1 1)
      rw [norm_mul, norm_mul, h2]
      nlinarith [norm_nonneg (P 1 0), norm_nonneg (f : ℚ_[2]), hP 1 0]
  · rw [e]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e01, norm_mul, norm_mul, h2, hDn, pow_succ]
    nlinarith [norm_nonneg ((f : ℚ_[2]) - (P 1 1 * t - P 0 1 / 2) / (P 0 0 - 2 * P 1 0 * t))]
  · rw [e]; simpa using hC

lemma aq_Dn_unit (P : LC.M2) (hP : IntN P) (hC : ‖P 1 0‖ ≤ 1/2) (hd : ‖P.det‖ = 1) (t : ℕ) :
    ‖P 0 0 - 2 * P 1 0 * t‖ = 1 := by
  have hA := aq_norm_A_unit P hP hC hd
  have ht := LC.norm_natCast_le t
  have h2 : ‖(2:ℚ_[2])‖ = 1/2 := by rw [norm_two_Q2]; norm_num
  have hsmall : ‖-(2 * P 1 0 * t)‖ < 1 := by
    rw [_root_.norm_neg, norm_mul, norm_mul, h2]
    nlinarith [norm_nonneg (P 1 0), norm_nonneg (t : ℚ_[2])]
  rw [sub_eq_add_neg]; exact aq_norm_add_small hA hsmall

lemma aq_cancel {P X Y : LC.M2} (hd : P.det ≠ 0) (h : P * X = P * Y) : X = Y :=
  ((Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hd)).mul_left_cancel h

lemma aq_det_translation (k : ℕ) : (translation k).det = 1 := by
  simp [translation, Matrix.det_fin_two]

lemma aq_det_translationInv (k : ℕ) : (LC.translationInv k).det = 1 := by
  simp [LC.translationInv, Matrix.det_fin_two]

end RamanujanLiftTower136.Tower.AH

namespace RamanujanLiftTower136.Tower.AH
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

theorem ah_Q (n : ℕ) (x : D) (hx : x ∈ levelOrder 0) (hu : ‖embedDyadic (nrd x)‖ = 1) (t : Vertex n) :
    (∀ e : D, (∃ a ∈ dyadicOrder n,
        psi e = translation (PadicInt.toZModPow n (phi (psi (conjugate x)) (t.val : ℤ_[2]))).val * a) →
      ∃ a ∈ dyadicOrder n, psi (x * e) = translation t.val * a) ∧
    (∀ e : D, (∃ a ∈ dyadicOrder n, psi (x * e) = translation t.val * a) →
      ∃ a ∈ dyadicOrder n,
        psi e = translation (PadicInt.toZModPow n (phi (psi (conjugate x)) (t.val : ℤ_[2]))).val * a) := by
  obtain ⟨hO, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hx
  have hP := psi_O_int hO
  have hB : ‖psi x 0 1‖ ≤ 1/2 := by
    have := (norm_le_pow_iff (psi x 0 1) 1).2 ⟨b, by rw [hb]⟩; simpa using this
  have hC : ‖psi x 1 0‖ ≤ 1/2 := by
    have := (norm_le_pow_iff (psi x 1 0) 1).2 ⟨c, by rw [hc]; ring⟩; simpa using this
  have hd : ‖(psi x).det‖ = 1 := by rw [det_psi]; exact hu
  have hd0 : (psi x).det ≠ 0 := by intro h; rw [h, _root_.norm_zero] at hd; exact zero_ne_one hd
  have hDn := aq_Dn_unit (psi x) hP hC hd t.val
  have hDn0 : psi x 0 0 - 2 * psi x 1 0 * (t.val : ℚ_[2]) ≠ 0 := by
    intro h; rw [h, _root_.norm_zero] at hDn; exact zero_ne_one hDn
  have hN : ‖psi x 1 1 * (t.val : ℚ_[2]) - psi x 0 1 / 2‖ ≤ 1 := by
    apply LC.lc3_na_sub (LC.lc3_mul_le (hP 1 1) (LC.norm_natCast_le _))
    rw [norm_div, norm_two_Q2, div_le_one (by norm_num)]; linarith
  have hq : ‖(psi x 1 1 * (t.val : ℚ_[2]) - psi x 0 1 / 2) /
      (psi x 0 0 - 2 * psi x 1 0 * (t.val : ℚ_[2]))‖ ≤ 1 := by
    rw [norm_div, hDn, div_one]; exact hN
  have hphi : ((phi (psi (conjugate x)) (t.val : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) =
      (psi x 1 1 * (t.val : ℚ_[2]) - psi x 0 1 / 2) / (psi x 0 0 - 2 * psi x 1 0 * (t.val : ℚ_[2])) := by
    have harg : ((psi (conjugate x)) 0 0 * (((t.val : ℤ_[2]) : ℚ_[2])) + (psi (conjugate x)) 0 1 / 2) /
        (2 * (psi (conjugate x)) 1 0 * (((t.val : ℤ_[2]) : ℚ_[2])) + (psi (conjugate x)) 1 1) =
        (psi x 1 1 * (t.val : ℚ_[2]) - psi x 0 1 / 2) /
          (psi x 0 0 - 2 * psi x 1 0 * (t.val : ℚ_[2])) := by
      rw [aq_psi_conj_adj x hd0, Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, PadicInt.coe_natCast]
      congr 1 <;> ring
    unfold phi; rw [harg]; exact LC.lc3_toPadicInt _ hq
  set f := PadicInt.toZModPow n (phi (psi (conjugate x)) (t.val : ℤ_[2])) with hfdef
  have hf : ‖(f.val : ℚ_[2]) - (psi x 1 1 * (t.val : ℚ_[2]) - psi x 0 1 / 2) /
      (psi x 0 0 - 2 * psi x 1 0 * (t.val : ℚ_[2]))‖ ≤ (1/2 : ℝ)^n := by
    rw [← hphi]; exact aq_val_close n _
  have hM := aq_M_mem n (psi x) hP hC hd t.val f.val hf
  set M := LC.translationInv t.val * psi x * translation f.val with hMdef
  have hTT : translation t.val * LC.translationInv t.val = 1 := (LC.translation_mem _).2.2
  have hTM : translation t.val * M = psi x * translation f.val := by
    rw [hMdef, ← mul_assoc, ← mul_assoc, hTT, one_mul]
  rw [LC.dyadicOrder_eq_LamN]
  refine ⟨?_, ?_⟩
  · rintro e ⟨a, ha, hea⟩
    refine ⟨M * a, LC.lamN_mul n hM ha, ?_⟩
    rw [psi_mul, hea, ← mul_assoc, ← mul_assoc, hTM]
  · rintro e ⟨a, ha, hea⟩
    have hdetM : M.det = (psi x).det := by
      rw [hMdef, Matrix.det_mul, Matrix.det_mul, aq_det_translation, aq_det_translationInv]; ring
    obtain ⟨hM', hMM'⟩ := aq_inv_mem n M hM (by rw [hdetM]; exact hd)
    refine ⟨(M.det)⁻¹ • M.adjugate * a, LC.lamN_mul n hM' ha, ?_⟩
    apply aq_cancel hd0
    rw [← psi_mul, hea, ← mul_assoc, ← hTM, mul_assoc, ← mul_assoc M, hMM', one_mul]

end RamanujanLiftTower136.Tower.AH

namespace RamanujanLiftTower136.Tower.AH
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma ah_loc_base (R : Place) {e : D} (he : e ∈ baseLattice) :
    localize R e ∈ completed (orderLattice : Set D) R :=
  subset_closure ⟨e, NG.E0_sub_O he, rfl⟩

lemma ah_rank_one {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (hM : M ≠ 0) (hd : M.det = 0) :
    ∃ N, M = NG.Mt (NG.lineIdx M) * N :=
  PN.pc_key M M hM (fun A B => by rw [← mul_add, Matrix.det_mul, hd, zero_mul])

lemma ah_Mt_ne {K : Type*} [Field K] (l : Option K) : NG.Mt l ≠ 0 := by
  intro h
  have := NG.exists_trace_Mt l
  obtain ⟨N, hN⟩ := this
  rw [h, zero_mul, Matrix.trace_zero] at hN
  exact zero_ne_one hN

lemma ah_lineIdx_Mt {K : Type*} [Field K] (l : Option K) : NG.lineIdx (NG.Mt l) = l := by
  have := NG.lineIdx_Mt_mul l 1 (by rw [mul_one]; exact ah_Mt_ne l)
  rwa [mul_one] at this

theorem ah_key (p n : ℕ) [Fact p.Prime] (hp : admissible p) (pi : F) (πO : OF) (hπ : (πO : F) = pi)
    (hP : P p = Ideal.span {πO}) (x : D) (hx : x ∈ baseLattice) (hnx : nrd x = pi) (t : Vertex n) :
    PN.Jl p (coordinateIdeal n t) (NG.lineIdx (NG.rho p x)) =
      (fun a => x * a) '' coordinateIdeal n
        (PadicInt.toZModPow n (phi (psi (conjugate x)) (t.val : ℤ_[2]))) := by
  have hxL : x ∈ levelOrder 0 := NG.base_eq_level ▸ hx
  have hu : ‖embedDyadic (nrd x)‖ = 1 := by
    obtain ⟨R0, hR0⟩ := exists_placeQ
    rw [hnx, ← hπ]
    have := NG.piR p hp pi πO hπ hP R0 (by rw [hR0]; exact (PN.pb_P_ne_Q p hp).symm)
    rw [hR0] at this
    exact norm_ed_unit πO this
  obtain ⟨hQ1, hQ2⟩ := ah_Q n x hxL hu t
  have hsubf := PN.pc_sub_base n _ (LC.coord_normalized n
    (PadicInt.toZModPow n (phi (psi (conjugate x)) (t.val : ℤ_[2])))).1
  have hsubt := PN.pc_sub_base n _ (LC.coord_normalized n t).1
  have hρx0 : NG.rho p x ≠ 0 := NG.rho_ne_zero p hp pi πO hπ hP x hx hnx
  have hdet : (NG.rho p x).det = 0 := NG.det_rho_pi p hp pi πO hπ hP x hx hnx
  have hpi0 : pi ≠ 0 := by rw [← hπ]; exact_mod_cast NG.piO_ne_zero p hp πO hP
  ext y
  constructor
  · rintro ⟨hyI, N, hN⟩
    have hyB : y ∈ baseLattice := hsubt hyI
    have hadj : (NG.rho p x).adjugate * NG.Mt (NG.lineIdx (NG.rho p x)) = 0 :=
      NG.adj_mul_eq_zero _ _ hdet (NG.det_Mt _) hρx0 (ah_Mt_ne _) (ah_lineIdx_Mt _).symm
    have h0 : NG.rho p (conjugate x * y) = 0 := by
      rw [NG.rho_mul p hp _ _ (NG.E0_conj hx) hyB, NG.rho_conj p hp, hN, ← mul_assoc, hadj, zero_mul]
    obtain ⟨e, he, hce⟩ := NG.rho_ker p hp _ (NG.E0_mul (NG.E0_conj hx) hyB) h0 πO hP
    have hye : y = x * e := by
      have h1 : x * (conjugate x * y) = pi • y := by
        rw [← mul_assoc, NG.mul_conj_NG, hnx, smul_mul_assoc, one_mul]
      rw [hce, mul_smul_comm, hπ] at h1
      exact (smul_right_injective D hpi0 h1).symm
    refine ⟨e, ⟨fun R _ => ah_loc_base R he, ?_⟩, hye.symm⟩
    exact hQ2 e (hye ▸ hyI.2)
  · rintro ⟨e, he, rfl⟩
    have heB : e ∈ baseLattice := hsubf he
    refine ⟨⟨fun R _ => ?_, hQ1 e he.2⟩, ?_⟩
    · rw [localize_mul]
      exact LC.completed_order_mul _ O_isOrder R _ (ah_loc_base R hx) _ (ah_loc_base R heB)
    · obtain ⟨N, hN⟩ := ah_rank_one _ hρx0 hdet
      exact ⟨N * NG.rho p e, by rw [NG.rho_mul p hp _ _ hx heB, ← mul_assoc, ← hN]⟩

end RamanujanLiftTower136.Tower.AH

namespace RamanujanLiftTower136.Tower.AH
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma ah_conj_neg (y : D) : conjugate (-y) = -conjugate y := by
  simp [conjugate]

lemma ah_phi_neg (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (t : ℤ_[2]) : phi (-g) t = phi g t := by
  unfold phi
  have h1 : (-g) 0 0 * (t : ℚ_[2]) + (-g) 0 1 / 2 = -(g 0 0 * (t : ℚ_[2]) + g 0 1 / 2) := by
    simp only [Matrix.neg_apply]; ring
  have h2 : 2 * (-g) 1 0 * (t : ℚ_[2]) + (-g) 1 1 = -(2 * g 1 0 * (t : ℚ_[2]) + g 1 1) := by
    simp only [Matrix.neg_apply]; ring
  rw [h1, h2, neg_div_neg_eq]

lemma ah_phi_sign (y z : D) (h : y = z ∨ y = -z) (t : ℤ_[2]) :
    phi (psi (conjugate y)) t = phi (psi (conjugate z)) t := by
  rcases h with rfl | rfl
  · rfl
  · rw [ah_conj_neg, psi_neg, ah_phi_neg]

lemma ah_line_neg (p : ℕ) [Fact p.Prime] (hp : admissible p) (y : D) :
    NG.lineIdx (NG.rho p (-y)) = NG.lineIdx (NG.rho p y) := by
  rw [NG.rho_neg p hp, NG.lineIdx_neg]

theorem ah_labels (p : ℕ) [Fact p.Prime] (hp : admissible p)
    (hcl : Nat.card (ClassSet (levelOrder 0)) = 1) (hnorm : normalizedGenerators p)
    (hpos : totallyPositive (primeGenerator p))
    (hprin : principalIdeal (primeGenerator p) = idealAsModule (P p)) :
    ∃ e : Option (ZMod p) ≃ Label p, ∀ s, ∃ x ∈ baseLattice, nrd x = primeGenerator p ∧
      NG.lineIdx (NG.rho p x) = s ∧ (x = generator p (e s) ∨ x = -generator p (e s)) := by
  obtain ⟨πO, hπ, hP⟩ := NG.pi_gen p (primeGenerator p) hprin
  have hx : ∀ s : Option (ZMod p), ∃ x ∈ baseLattice, nrd x = primeGenerator p ∧
      NG.lineIdx (NG.rho p x) = s :=
    fun s => NG.exists_line p hp (primeGenerator p) πO hπ hP hpos hcl s
  choose x hxB hxn hxl using hx
  have hj : ∀ s, ∃ j : Label p, x s = generator p j ∨ x s = -generator p j :=
    fun s => (hnorm.2.2.1 (x s) (hxB s) (hxn s)).exists
  choose g hg using hj
  have hinj : Function.Injective g := by
    intro s s' hss
    have e1 := hg s
    have e2 := hg s'
    rw [hss] at e1
    have hl : NG.lineIdx (NG.rho p (x s)) = NG.lineIdx (NG.rho p (x s')) := by
      rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2, ah_line_neg p hp]
      · rw [h1, h2, ah_line_neg p hp]
      · rw [h1, h2]
    rw [hxl, hxl] at hl
    exact hl
  have hcard : Fintype.card (Option (ZMod p)) = Fintype.card (Label p) := by
    rw [Fintype.card_option, ZMod.card, Fintype.card_fin, hnorm.1]
  have hbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩
  exact ⟨Equiv.ofBijective g hbij, fun s => ⟨x s, hxB s, hxn s, hxl s, hg s⟩⟩

lemma ah_class_mulLeft (z : Dˣ) (J : Set D) :
    idealClass ((fun a => (z : D) * a) '' J) = idealClass J :=
  (Quot.sound ⟨z, rfl⟩).symm

noncomputable def ah_unit (x : D) (hx : nrd x ≠ 0) : Dˣ where
  val := x
  inv := (nrd x)⁻¹ • conjugate x
  val_inv := by rw [mul_smul_comm, NG.mul_conj_NG, smul_smul, inv_mul_cancel₀ hx, one_smul]
  inv_val := by rw [smul_mul_assoc, NG.conj_mul_NG, smul_smul, inv_mul_cancel₀ hx, one_smul]

lemma ah_class_mulLeft' (x : D) (hx : nrd x ≠ 0) (J : Set D) :
    idealClass ((fun a => x * a) '' J) = idealClass J :=
  ah_class_mulLeft (ah_unit x hx) J

lemma ah_hecke_lines (p n : ℕ) [Fact p.Prime] (hp : admissible p) (h : IdealClass → ℂ) (t : Vertex n) :
    hecke p (levelOrder n) h (vertexClass n t) =
      ∑ s : Option (ZMod p), h (idealClass (PN.Jl p (coordinateIdeal n t) s)) := by
  set I := coordinateIdeal n t
  have hI : LC.normalized n I := (LC.coord_normalized n t).1
  have hq : idealClass (Quot.out (vertexClass n t)) = idealClass I := Quot.out_eq _
  obtain ⟨z, hz⟩ := (Equivalence.eqvGen_iff LC.lc_idealEquivalent_equivalence).1 (Quot.eqvGen_exact hq)

  unfold hecke
  set I' := Quot.out (vertexClass n t)

  let g : {J : Set D // primeNeighbor p (levelOrder n) I' J} →
      {J : Set D // primeNeighbor p (levelOrder n) I J} :=
    fun J => ⟨(fun a => (z : D) * a) '' J.1, by rw [hz]; exact (PN.neighbor_mulLeft p n z I' J.1).2 J.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro J J' hJJ
      have h1 := congrArg (fun S => (fun a => ((z⁻¹ : Dˣ) : D) * a) '' S) (congrArg Subtype.val hJJ)
      simp only [g, PN.image_inv_image] at h1
      exact Subtype.ext h1
    · rintro ⟨J, hJ⟩
      refine ⟨⟨(fun a => ((z⁻¹ : Dˣ) : D) * a) '' J, ?_⟩, Subtype.ext (PN.image_image_inv z J)⟩
      rw [← PN.neighbor_mulLeft p n z, PN.image_image_inv, ← hz]; exact hJ
  have e1 : (∑ᶠ J : {J : Set D // primeNeighbor p (levelOrder n) I' J}, h (idealClass J.val)) =
      ∑ᶠ J : {J : Set D // primeNeighbor p (levelOrder n) I J}, h (idealClass J.val) := by
    rw [← finsum_comp_equiv (Equiv.ofBijective g hg)]
    apply finsum_congr
    intro J
    simp only [Equiv.ofBijective_apply, g]
    rw [ah_class_mulLeft]
  rw [e1]
  let f : Option (ZMod p) → {J : Set D // primeNeighbor p (levelOrder n) I J} :=
    fun s => ⟨PN.Jl p I s, PN.pb_Jl_neighbor p n hp I hI s⟩
  have hf : Function.Bijective f := by
    refine ⟨fun s s' hss => PN.pc_Jl_injective p n hp I hI s s' (congrArg Subtype.val hss), ?_⟩
    rintro ⟨J, hJ⟩
    obtain ⟨s, rfl⟩ := PN.pc_neighbor_is_Jl p n hp I J hI hJ
    exact ⟨s, rfl⟩
  rw [← finsum_comp_equiv (Equiv.ofBijective f hf), finsum_eq_sum_of_fintype]
  rfl

end RamanujanLiftTower136.Tower.AH

namespace RamanujanLiftTower136.Tower.AH
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

theorem ah_equation (p n : ℕ) (hp : admissible p)
    (hcl : Nat.card (ClassSet (levelOrder 0)) = 1) (hnorm : normalizedGenerators p)
    (hpos : totallyPositive (primeGenerator p))
    (hprin : principalIdeal (primeGenerator p) = idealAsModule (P p))
    (h : IdealClass → ℂ) (t : Vertex n) :
    adjacency p n (fun s => h (vertexClass n s)) t = hecke p (levelOrder n) h (vertexClass n t) := by
  haveI : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨πO, hπ, hP⟩ := NG.pi_gen p (primeGenerator p) hprin
  have hpi0 : primeGenerator p ≠ 0 := by rw [← hπ]; exact_mod_cast NG.piO_ne_zero p hp πO hP
  obtain ⟨e, he⟩ := ah_labels p hp hcl hnorm hpos hprin
  rw [ah_hecke_lines p n hp h t]
  show ∑ j, h (vertexClass n (neighbor p n t j)) = _
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨x, hxB, hxn, hxl, hsgn⟩ := he s
  have hk := ah_key p n hp _ πO hπ hP x hxB hxn t
  rw [hxl] at hk
  rw [hk, ah_class_mulLeft' x (by rw [hxn]; exact hpi0)]
  unfold vertexClass neighbor neighborMatrix
  rw [ah_phi_sign x (generator p (e s)) hsgn]

end RamanujanLiftTower136.Tower.AH

open RamanujanLiftTower136.Tower in
theorem solution (p n : ℕ) (hp : admissible p) (hn : 1 ≤ n)
    (h : IdealClass → ℂ) (t : Vertex n) :
    adjacency p n (fun s => h (vertexClass n s)) t = hecke p (levelOrder n) h (vertexClass n t) := by
  obtain ⟨htp, hprin, -, -⟩ := balanced_generator_arithmetic p hp
  exact AH.ah_equation p n hp level_zero_class_number_one (labels_normalized p hp) htp hprin h t
