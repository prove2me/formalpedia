-- Prove2me | solution 1 for TaylorInv.eq_A30
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T05:01:12.114549+00:00
-- url     : https://prove2.me/submissions/bd8cd195-ff10-4340-b792-42104972841f

import Mathlib
import Definitions.hex_d1.hex_42.Def_TaylorInv_Policies
open scoped BigOperators

namespace WaterFill

variable {V : Type*} [Fintype V]

noncomputable def clipped (c r : V → ℝ) (lam : ℝ) (v : V) : ℝ :=
  max 0 (c v - lam*r v)

noncomputable def loss (c r z : V → ℝ) : ℝ :=
  ∑ v, (z v - c v)^2 / (2*r v)

theorem one_term (c r lam z : ℝ) (hr : 0 < r) (hz : 0 ≤ z) :
    let x := max 0 (c-lam*r)
    (z-c)^2/(2*r) - (x-c)^2/(2*r) ≥ (z-x)^2/(2*r) - lam*(z-x) := by
  let x := max 0 (c-lam*r)
  change (z-x)^2/(2*r) - lam*(z-x) ≤ (z-c)^2/(2*r) - (x-c)^2/(2*r)
  have E : (z-c)^2/(2*r) - (x-c)^2/(2*r) =
      (z-x)^2/(2*r) + ((x-c)/r)*(z-x) := by
    field_simp [hr.ne'] <;> ring
  rw [E]
  by_cases h : 0 ≤ c-lam*r
  · have hx : x=c-lam*r := max_eq_right h
    have H : (x-c)/r = -lam := by rw [hx]; field_simp [hr.ne'] <;> ring
    rw [H]
    ring_nf
    exact le_rfl
  · have hx : x=0 := max_eq_left (le_of_not_ge h)
    have H : -lam≤(x-c)/r := by
      apply (le_div_iff₀ hr).mpr
      rw [hx]
      linarith only [lt_of_not_ge h]
    have hn : 0 ≤ z-x := by simpa [hx] using hz
    have K := mul_le_mul_of_nonneg_right H hn
    linarith only [K]

theorem loss_gap (c r : V → ℝ) (hr : ∀ v, 0 < r v) (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hbind : lam=0 ∨ (∑ v,clipped c r lam v)=cap)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) (hcap : (∑ v,z v)≤cap) :
    (∑ v, (z v-clipped c r lam v)^2/(2*r v)) ≤
      loss c r z - loss c r (clipped c r lam) := by
  let x := clipped c r lam
  change (∑ v, (z v-x v)^2/(2*r v)) ≤ loss c r z - loss c r x
  have E : 0 ≤ -(lam*((∑ v,z v) - ∑ v,x v)) := by
    rcases hbind with H | H
    · simp [H]
    · change ∑ v,x v=cap at H
      rw [H]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hcap))
  calc
    _ ≤ (∑ v, (z v-x v)^2/(2*r v)) - lam*((∑ v,z v)-(∑ v,x v)) := by linarith
    _ = ∑ v, ((z v-x v)^2/(2*r v) - lam*(z v-x v)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ v, ((z v-c v)^2/(2*r v) - (x v-c v)^2/(2*r v)) :=
      Finset.sum_le_sum (fun v _ => one_term (c v) (r v) lam (z v) (hr v) (hz v))
    _ = _ := by simp only [loss,Finset.sum_sub_distrib]

theorem clipped_minimizes_uniquely (c r : V → ℝ) (hr : ∀ v, 0 < r v)
    (lam cap : ℝ) (hlam : 0 ≤ lam) (hbind : lam=0 ∨ (∑ v,clipped c r lam v)=cap)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) (hcap : (∑ v,z v)≤cap) :
    loss c r (clipped c r lam) ≤ loss c r z ∧
      (loss c r z ≤ loss c r (clipped c r lam) → z=clipped c r lam) := by
  let x := clipped c r lam
  change loss c r x ≤ loss c r z ∧ (loss c r z ≤ loss c r x → z=x)
  have E := loss_gap c r hr lam cap hlam hbind z hz hcap
  have hnon (v : V) : 0 ≤ (z v-x v)^2/(2*r v) := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hr v).le)
  have H := Finset.sum_nonneg (fun v _ => hnon v) |>.trans E
  refine ⟨sub_nonneg.mp H,?_⟩
  intro hc
  funext v
  have S : (z v-x v)^2/(2*r v) ≤ ∑ i,(z i-x i)^2/(2*r i) :=
    Finset.single_le_sum (f := fun i : V => (z i-x i)^2/(2*r i))
      (fun i _ => hnon i) (Finset.mem_univ _)
  have H0 : (z v-x v)^2/(2*r v) ≤ 0 := (S.trans E).trans (sub_nonpos.mpr hc)
  have Hsq : (z v-x v)^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    have Hn := (div_le_iff₀ (mul_pos (by norm_num) (hr v))).mp H0
    simpa using Hn
  exact sub_eq_zero.mp (by simpa [pow_two] using Hsq)

theorem exists_clipping_multiplier (c r : V → ℝ) (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 < r i)
    (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (∑ v,clipped c r lam v)≤cap ∧
      (lam=0 ∨ (∑ v,clipped c r lam v)=cap) := by
  let F (lam : ℝ) := ∑ v,clipped c r lam v
  have hF0 : F 0 = ∑ v,c v := by
    simp [F,clipped,hc,max_eq_right]
  by_cases h : F 0 ≤ cap
  · exact ⟨0,le_rfl,h,Or.inl rfl⟩
  let L : ℝ := ∑ v,c v/r v
  have hL : 0 ≤ L := Finset.sum_nonneg (fun v _ => div_nonneg (hc v) (hr v).le)
  have hFL : F L = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have K : c v/r v ≤ L := Finset.single_le_sum (f := fun i : V => c i/r i)
      (fun i _ => div_nonneg (hc i) (hr i).le) (Finset.mem_univ _)
    exact max_eq_left (sub_nonpos.mpr ((div_le_iff₀ (hr v)).mp K))
  have C : Continuous F := by
    apply continuous_finset_sum
    intro i hi
    exact continuous_const.max (continuous_const.sub (continuous_id.mul continuous_const))
  have hc' : cap ∈ Set.Icc (F L) (F 0) := ⟨by simpa only [hFL] using hcap,le_of_lt (lt_of_not_ge h)⟩
  obtain ⟨lam,hlam,hv⟩ := intermediate_value_Icc' hL C.continuousOn hc'
  exact ⟨lam,hlam.1,hv.le,Or.inr hv⟩

#print axioms clipped_minimizes_uniquely
#print axioms exists_clipping_multiplier
end WaterFill


open scoped BigOperators
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} (M : Model J P Ω) (ω : Ω)
variable (hb : ∀ j, 0 < M.b j+M.h' j)
variable (hd : ∀ j, 0 < M.densAtBase j ω)

include hb hd in
theorem allocation_r_pos (j : Fin J) : 0 < M.r j ω := by
  unfold Model.r
  exact one_div_pos.mpr (mul_pos (hb j) (hd j))

include hb hd in
theorem allocation_loss_diff (x y : Fin J → ℝ) :
    M.taylorObj x ω-M.taylorObj y ω =
      WaterFill.loss (fun j => M.sEch j ω) (fun j => M.r j ω) x -
        WaterFill.loss (fun j => M.sEch j ω) (fun j => M.r j ω) y := by
  unfold Model.taylorObj WaterFill.loss
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  let k := (M.b j+M.h' j)*M.densAtBase j ω
  let s := M.baseStock j ω
  let a := M.h₀
  have hk : k ≠ 0 := (mul_pos (hb j) (hd j)).ne'
  change (-a*(x j-s)+k/2*(x j-s)^2) - (-a*(y j-s)+k/2*(y j-s)^2) =
    (x j-(s+a*(1/k)))^2/(2*(1/k)) - (y j-(s+a*(1/k)))^2/(2*(1/k))
  field_simp [hk] <;> ring

def IsTaylorMin (cap : ℝ) (x : Fin J → ℝ) : Prop :=
  x ∈ feasible cap ∧ ∀ z ∈ feasible cap, M.taylorObj x ω ≤ M.taylorObj z ω

include hb hd in
theorem allocation_certificate (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hc : (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)≤cap)
    (hbind : lam=0 ∨ (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)=cap) :
    let x := WaterFill.clipped (fun j => M.sEch j ω) (fun j => M.r j ω) lam
    IsTaylorMin M ω cap x ∧ (∀ y, IsTaylorMin M ω cap y → y=x) := by
  let c := fun j => M.sEch j ω
  let r := fun j => M.r j ω
  let x := WaterFill.clipped c r lam
  change IsTaylorMin M ω cap x ∧ (∀ y, IsTaylorMin M ω cap y → y=x)
  have hfeas : x ∈ feasible cap := by
    refine ⟨fun i => le_max_left _ _,hc⟩
  have hr : ∀ j, 0<r j := allocation_r_pos M ω hb hd
  have key (z : Fin J → ℝ) (hz : z ∈ feasible cap) :=
    WaterFill.clipped_minimizes_uniquely c r hr lam cap hlam hbind z hz.1 hz.2
  have hmin : IsTaylorMin M ω cap x := by
    refine ⟨hfeas,?_⟩
    intro z hz
    have H := (key z hz).1
    have E := allocation_loss_diff M ω hb hd z x
    change WaterFill.loss c r x ≤ WaterFill.loss c r z at H
    change M.taylorObj z ω - M.taylorObj x ω = WaterFill.loss c r z - WaterFill.loss c r x at E
    linarith only [H,E]
  refine ⟨hmin,?_⟩
  intro y hy
  apply (key y hy.1).2
  have H := hy.2 x hfeas
  have E := allocation_loss_diff M ω hb hd y x
  change WaterFill.loss c r y ≤ WaterFill.loss c r x
  change M.taylorObj y ω - M.taylorObj x ω = WaterFill.loss c r y - WaterFill.loss c r x at E
  linarith only [H,E]

include hb hd in
theorem allocation_by_multiplier (lam cap : ℝ) (hlam : 0 ≤ lam)
    (hc : (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)≤cap)
    (hbind : lam=0 ∨ (∑ j,WaterFill.clipped (fun i => M.sEch i ω) (fun i => M.r i ω) lam j)=cap) :
    M.taAlloc cap ω = fun j => max 0 (M.sEch j ω - lam*M.r j ω) := by
  let x := WaterFill.clipped (fun j => M.sEch j ω) (fun j => M.r j ω) lam
  obtain ⟨H,U⟩ := allocation_certificate M ω hb hd lam cap hlam hc hbind
  have hex : ∃ y, IsTaylorMin M ω cap y := ⟨x,H⟩
  change M.taAlloc cap ω = x
  apply U _
  exact Classical.epsilon_spec hex

include hb hd in
theorem allocation_exists_unique (hc : ∀ j, 0 ≤ M.sEch j ω) (cap : ℝ) (hcap : 0 ≤ cap) :
    ∃! z : Fin J → ℝ, z ∈ feasible cap ∧ ∀ z' ∈ feasible cap, M.taylorObj z ω ≤ M.taylorObj z' ω := by
  obtain ⟨lam,hlam,hbnd,hs⟩ := WaterFill.exists_clipping_multiplier
    (fun j => M.sEch j ω) (fun j => M.r j ω) hc (allocation_r_pos M ω hb hd) cap hcap
  obtain ⟨H,U⟩ := allocation_certificate M ω hb hd lam cap hlam hbnd hs
  exact ⟨_,H,U⟩

#print axioms allocation_by_multiplier
#print axioms allocation_exists_unique
end TaylorInv

namespace TaylorInv

theorem allocation_in_full_active_interval {J P : ℕ} {Ω : Type*}
    (M : Model J P Ω) (ω : Ω) (hJ : 0 < J)
    (hb : ∀ j, 0 < M.b j + M.h' j) (hd : ∀ j, 0 < M.densAtBase j ω)
    (cap : ℝ)
    (hlo : (∑ j, (M.sEch j ω - M.mMin ω * M.r j ω)) < cap)
    (hhi : cap < ∑ j, M.sEch j ω) :
    M.taAlloc cap ω = fun j =>
      M.baseStock j ω - ((∑ i, M.baseStock i ω) - cap) / (∑ i, M.r i ω) * M.r j ω := by
  let c := fun j => M.sEch j ω
  let r := fun j => M.r j ω
  let T := ∑ j, r j
  let C := ∑ j, c j
  let lam := (C-cap)/T
  letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  have hr : ∀ j, 0 < r j := allocation_r_pos M ω hb hd
  have hT : 0 < T := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  have hlo' : C - M.mMin ω * T < cap := by
    change (∑ j, (c j - M.mMin ω * r j)) < cap at hlo
    simpa [C,T,Finset.sum_sub_distrib,Finset.mul_sum] using hlo
  have hlam : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hhi.le) hT.le
  have hlammin : lam < M.mMin ω :=
    (div_lt_iff₀ hT).mpr (by linarith only [hlo'])
  have hmin (j) : M.mMin ω ≤ M.m j ω :=
    ciInf_le (Set.finite_range (fun j => M.m j ω)).bddBelow j
  have hel (j) : 0 ≤ c j - lam*r j := by
    rw [sub_nonneg]
    exact (le_div_iff₀ (hr j)).mp (hlammin.le.trans (hmin j))
  have hs : (∑ j, WaterFill.clipped c r lam j) = cap := by
    simp only [WaterFill.clipped,max_eq_right (hel _),Finset.sum_sub_distrib,← Finset.mul_sum]
    change C - lam*T = cap
    dsimp [lam]
    field_simp [hT.ne']
    <;> ring
  have E := allocation_by_multiplier M ω hb hd lam cap hlam hs.le (Or.inr hs)
  rw [E]
  funext j
  rw [max_eq_right (hel j)]
  change c j - lam*r j = _
  have E' : C = (∑ i, M.baseStock i ω) + M.h₀*T := by
    simp [C,c,Model.sEch,Finset.sum_add_distrib,Finset.mul_sum,T,r]
  change M.baseStock j ω + M.h₀*r j - (C-cap)/T*r j = _
  rw [E']
  change _ = M.baseStock j ω - ((∑ i,M.baseStock i ω)-cap)/T*r j
  field_simp [hT.ne']
  <;> ring

#print axioms allocation_in_full_active_interval
end TaylorInv

open MeasureTheory ProbabilityTheory
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA hb in
theorem region_two_raw_coefficients (ω : Ω)
    (hd : ∀ j, M.ℓ j ≤ M.densAtBase j ω ∧ M.densAtBase j ω ≤ M.u j) :
    (∀ j, 0 < M.pc j) ∧ (∀ j, 0 < M.r j ω) ∧
    (∀ j, M.r j ω ≤ M.α * M.pc j) ∧
    (∀ j, M.tc j ≤ M.α * M.r j ω) := by
  have hud (j : Fin J) := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  have hdf (j : Fin J) := (hA.ℓ_pos j).trans_le (hd j).1
  have hp (j : Fin J) : 0 < M.pc j := one_div_pos.mpr (mul_pos (hb j) (hud j))
  have hr (j : Fin J) : 0 < M.r j ω := one_div_pos.mpr (mul_pos (hb j) (hdf j))
  have hrat (j : Fin J) : M.u j / M.ℓ j ≤ M.α :=
    le_ciSup (Set.finite_range (fun j => M.u j / M.ℓ j)).bddAbove j
  have H (j : Fin J) : M.u j ≤ M.α * M.ℓ j := (div_le_iff₀ (hA.ℓ_pos j)).mp (hrat j)
  refine ⟨hp,hr,?_,?_⟩
  · intro j
    have αpos : 0 ≤ M.α := (div_nonneg (hud j).le (hA.ℓ_pos j).le).trans (hrat j)
    have U : M.u j ≤ M.α * M.densAtBase j ω :=
      (H j).trans (mul_le_mul_of_nonneg_left (hd j).1 αpos)
    unfold Model.r Model.pc
    rw [mul_one_div, div_le_div_iff₀ (mul_pos (hb j) (hdf j)) (mul_pos (hb j) (hud j))]
    simpa [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left U (hb j).le
  · intro j
    have U : M.densAtBase j ω ≤ M.α * M.ℓ j := (hd j).2.trans (H j)
    unfold Model.tc Model.r
    rw [mul_one_div, div_le_div_iff₀ (mul_pos (hb j) (hA.ℓ_pos j)) (mul_pos (hb j) (hdf j))]
    simpa [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left U (hb j).le

include hA hb in
theorem region_two_coeff_bound (ω : Ω) (hJ : 0 < J)
    (hd : ∀ j, M.ℓ j ≤ M.densAtBase j ω ∧ M.densAtBase j ω ≤ M.u j) :
    (∑ j, (M.r j ω)^2/(2*M.pc j)) / (∑ j, M.r j ω)^2
      ≤ M.α^3 / (2*M.tMin*J) := by
  obtain ⟨hp,hr,hrp,htr⟩ := region_two_raw_coefficients M hA hb ω hd
  letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  let T := ∑ j,M.r j ω
  let V := ∑ j,(M.r j ω)^2/(2*M.pc j)
  change V/T^2 ≤ M.α^3/(2*M.tMin*J)
  have hT : 0<T := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hα : 1 ≤ M.α := by
    let j : Fin J := ⟨0,hJ⟩
    have H : 1 ≤ M.u j / M.ℓ j :=
      (le_div_iff₀ (hA.ℓ_pos j)).mpr (by simpa using hA.ℓ_le_u j)
    exact H.trans (le_ciSup (Set.finite_range (fun j => M.u j/M.ℓ j)).bddAbove j)
  have htc (j : Fin J) : 0 < M.tc j := one_div_pos.mpr (mul_pos (hb j) (hA.ℓ_pos j))
  have htm : 0 < M.tMin := by
    obtain ⟨j,hj⟩ := exists_eq_ciInf_of_finite (f := fun j => M.tc j)
    unfold Model.tMin
    rw [← hj]
    exact htc j
  have htle (j : Fin J) : M.tMin ≤ M.tc j :=
    ciInf_le (Set.finite_range (fun j => M.tc j)).bddBelow j
  have hsum : (J:ℝ)*M.tMin ≤ M.α*T := by
    dsimp [T]
    rw [Finset.mul_sum]
    calc
      _ = ∑ _j : Fin J, M.tMin := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => (htle j).trans (htr j))
  have hV : V ≤ M.α*T/2 := by
    dsimp [V,T]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum (fun j _ => ?_)
    apply (div_le_iff₀ (mul_pos (by norm_num) (hp j))).mpr
    have H := mul_le_mul_of_nonneg_left (hrp j) (hr j).le
    nlinarith only [H]
  have hnum : V/T^2 ≤ M.α/(2*T) := by
    apply (div_le_iff₀ (pow_pos hT 2)).mpr
    have E : M.α / (2*T) * T^2 = M.α*T/2 := by
      field_simp [hT.ne']
      <;> ring
    rwa [E]
  have hden : M.α/(2*T) ≤ M.α^2/(2*M.tMin*J) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hT)
      (mul_pos (mul_pos (by norm_num) htm) hJ')).mpr
    have H := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*M.α by linarith)
    nlinarith only [H]
  refine hnum.trans (hden.trans ?_)
  apply div_le_div_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) htm.le) hJ'.le)
  calc
    M.α^2 = M.α^2 * 1 := (mul_one _).symm
    _ ≤ M.α^2 * M.α := mul_le_mul_of_nonneg_left hα (sq_nonneg _)
    _ = _ := by ring

#print axioms region_two_raw_coefficients
#print axioms region_two_coeff_bound
end TaylorInv


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
include hA

theorem density_nonnegative (j : Fin J) (e : ℝ) : 0 ≤ M.f j e := by
  by_cases h : e ∈ Set.Icc (M.lo j) (M.hi j)
  · exact (hA.ℓ_pos j).le.trans (hA.f_mem j e h).1
  · rw [hA.f_zero_off j e h]

theorem density_integrable (j : Fin J) : Integrable (M.f j) := by
  by_contra h
  have E := hA.f_integral j
  rw [integral_undef h] at E
  norm_num at E

theorem support_order (j : Fin J) : M.lo j ≤ M.hi j := by
  by_contra! h
  have hz : M.f j = fun _ => 0 := by
    funext x
    exact hA.f_zero_off j x (fun H => not_le_of_gt h (H.1.trans H.2))
  have E := hA.f_integral j
  rw [hz] at E
  simp at E

theorem critFrac_pos_le_one (hb : ∀ j, 0 < M.b j + M.h' j) (j : Fin J) :
    0 < M.critFrac j ∧ M.critFrac j ≤ 1 := by
  have h' : 0 ≤ M.h' j := hA.h₀_nonneg.trans (hA.h₀_le_h' j)
  have hbj : 0 < M.b j := by linarith [hb j,hA.h'_le_b j j]
  unfold Model.critFrac
  exact ⟨div_pos hbj (hb j),(div_le_one (hb j)).mpr (by linarith)⟩

theorem cdf_at_upper (j : Fin J) (ω : Ω) :
    M.condCDF j ω (M.meanShift j ω+M.hi j) = 1 := by
  unfold Model.condCDF
  rw [show M.meanShift j ω+M.hi j-M.meanShift j ω=M.hi j by ring]
  rw [← integral_indicator measurableSet_Iic]
  have E : (Set.Iic (M.hi j)).indicator (M.f j) = M.f j := by
    funext x
    by_cases h : x ∈ Set.Iic (M.hi j)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h,hA.f_zero_off j x (fun H => h H.2)]
  rw [E]
  exact hA.f_integral j

theorem cdf_below_lower (j : Fin J) (ω : Ω) (z : ℝ)
    (hz : z < M.meanShift j ω+M.lo j) : M.condCDF j ω z = 0 := by
  unfold Model.condCDF
  rw [← integral_indicator measurableSet_Iic]
  have E : (Set.Iic (z-M.meanShift j ω)).indicator (M.f j) = fun _ => 0 := by
    funext x
    by_cases h : x ∈ Set.Iic (z-M.meanShift j ω)
    · rw [Set.indicator_of_mem h]
      apply hA.f_zero_off j x
      intro H
      change x ≤ z-M.meanShift j ω at h
      linarith [H.1]
    · rw [Set.indicator_of_notMem h]
  rw [E]
  simp

/-- Bounded density and nonnegative demand support imply the linear
upper bound on the conditional CDF, including negative z. -/
theorem cdf_le_density_bound (j : Fin J) (ω : Ω) (z : ℝ)
    (hl : -M.meanShift j ω ≤ M.lo j) :
    M.condCDF j ω z ≤ M.u j * max z 0 := by
  let c := M.meanShift j ω
  let L : Set ℝ := Set.Iic (z-c)
  let R : Set ℝ := Set.Icc (-c) (z-c)
  have hf : Integrable (L.indicator (M.f j)) :=
    (density_integrable M hA j).integrableOn.integrable_indicator measurableSet_Iic
  have hg : Integrable (R.indicator (fun _ : ℝ => M.u j)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact integrableOn_const (by
      dsimp [R]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top) (by finiteness)
  have hn : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  have hle : L.indicator (M.f j) ≤ R.indicator (fun _ => M.u j) := by
    intro x
    have H0 : 0 ≤ R.indicator (fun _ => M.u j) x := by
      by_cases hw : x ∈ R <;> simp [hw,hn]
    by_cases hL : x ∈ L
    · rw [Set.indicator_of_mem hL]
      by_cases hs : x ∈ Set.Icc (M.lo j) (M.hi j)
      · have hw : x ∈ R := ⟨hl.trans hs.1,hL⟩
        rw [Set.indicator_of_mem hw]
        exact (hA.f_mem j x hs).2
      · rw [hA.f_zero_off j x hs]
        exact H0
    · rw [Set.indicator_of_notMem hL]
      exact H0
  have H := integral_mono hf hg hle
  rw [integral_indicator measurableSet_Iic, integral_indicator_const _ measurableSet_Icc] at H
  change M.condCDF j ω z ≤ _ at H
  have HR : (volume : Measure ℝ).real R = max z 0 := by
    simp only [R,measureReal_def,Real.volume_Icc]
    rw [show z-c - -c = z by ring, ENNReal.toReal_ofReal']
  rwa [HR,smul_eq_mul,mul_comm (max z 0)] at H

#print axioms density_integrable
#print axioms cdf_at_upper
#print axioms cdf_le_density_bound
end TaylorInv


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)
include hA hb

/-- The infimum quantile stays in the support and commutes with the
location shift, without any strict monotonicity assumption on its CDF. -/
theorem stock_support_and_shift (j : Fin J) (ω : Ω) :
    M.baseStock j ω - M.meanShift j ω ∈ Set.Icc (M.lo j) (M.hi j) ∧
      M.baseStock j ω = M.meanShift j ω + M.noiseQuantile j := by
  let c := M.meanShift j ω
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  let N : Set ℝ := {e | M.critFrac j ≤ M.noiseCDF j e}
  have hq := critFrac_pos_le_one M hA hb j
  have ha : c+M.hi j ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (c+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2
  have hlow (z : ℝ) (hz : z ∈ A) : c+M.lo j ≤ z := by
    by_contra! h
    change M.critFrac j ≤ M.condCDF j ω z at hz
    rw [cdf_below_lower M hA j ω z h] at hz
    exact (not_le_of_gt hq.1) hz
  have hAbdd : BddBelow A := ⟨c+M.lo j,fun z hz => hlow z hz⟩
  have hAne : A.Nonempty := ⟨_,ha⟩
  have hMove (e : ℝ) : e ∈ N ↔ c+e ∈ A := by
    change M.critFrac j ≤ M.noiseCDF j e ↔ M.critFrac j ≤ M.condCDF j ω (c+e)
    unfold Model.condCDF Model.noiseCDF
    rw [show c+e-M.meanShift j ω=e by dsimp [c]; ring]
  have hNne : N.Nonempty := ⟨M.hi j,(hMove _).mpr ha⟩
  have hNbdd : BddBelow N := ⟨M.lo j,fun e he => by
    have H := hlow (c+e) ((hMove _).mp he)
    linarith⟩
  change sInf A - c ∈ Set.Icc (M.lo j) (M.hi j) ∧ sInf A=c+sInf N
  refine ⟨⟨?_,?_⟩,le_antisymm ?_ ?_⟩
  · have H := le_csInf hAne hlow
    linarith
  · have H := csInf_le hAbdd ha
    linarith
  · have H : sInf A-c ≤ sInf N := by
      apply le_csInf hNne
      intro e he
      have E := csInf_le hAbdd ((hMove e).mp he)
      linarith
    linarith
  · apply le_csInf hAne
    intro z hz
    have H : z-c ∈ N := (hMove _).mpr (by rwa [show c+(z-c)=z by ring])
    have E := csInf_le hNbdd H
    linarith

theorem densAtBase_mem_bounds (j : Fin J) (ω : Ω) :
    M.ℓ j ≤ M.densAtBase j ω ∧ M.densAtBase j ω ≤ M.u j :=
  hA.f_mem j _ (stock_support_and_shift M hA hb j ω).1

theorem base_stock_lower_local :
    ∀ᵐ ω ∂μ, ∀ j, M.b j * M.pc j ≤ M.baseStock j ω := by
  filter_upwards [hA.demand_mem] with ω hω
  intro j
  let c := M.meanShift j ω
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  have hq := critFrac_pos_le_one M hA hb j
  have hu : 0 < M.u j := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  have hlo : -c ≤ M.lo j := by
    have E := (hω j (M.lo j) ⟨le_rfl,support_order M hA j⟩).1
    change 0 ≤ c+M.lo j at E
    linarith
  have ha : c+M.hi j ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (c+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2
  have hweight : M.b j*M.pc j=M.critFrac j/M.u j := by
    unfold Model.pc Model.critFrac
    field_simp [hu.ne', (hb j).ne'] <;> ring
  change M.b j*M.pc j ≤ sInf A
  rw [hweight]
  apply le_csInf ⟨_,ha⟩
  intro z hz
  change M.critFrac j ≤ M.condCDF j ω z at hz
  have H := hz.trans (cdf_le_density_bound M hA j ω z hlo)
  have hz0 : 0 ≤ z := by
    by_contra! h
    rw [max_eq_right h.le,mul_zero] at H
    exact (not_le_of_gt hq.1) H
  rw [max_eq_left hz0] at H
  exact (div_le_iff₀ hu).mpr (by linarith [H,mul_comm (M.u j) z])

#print axioms stock_support_and_shift
#print axioms densAtBase_mem_bounds
#print axioms base_stock_lower_local
end TaylorInv


open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace TaylorInv

theorem stock_sum_centering {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j) (ω : Ω) :
    M.centredSum μ ω = (∑ j,M.baseStock j ω) - M.taOrder μ := by
  let K : ℝ := ∑ j, (M.γ j + M.noiseQuantile j)
  let Z (v : Ω) : ℝ := ∑ j, ∑ p, M.β j p * M.X j p v
  have E (v : Ω) : (∑ j,M.baseStock j v) = K + Z v := by
    calc
      _ = ∑ j, ((M.γ j+M.noiseQuantile j)+∑ p,M.β j p*M.X j p v) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [(stock_support_and_shift M hA hb j v).2,Model.meanShift]
        ring
      _ = _ := by simp only [K,Z,Finset.sum_add_distrib]
  have hi (j : Fin J) (p : Fin P) : Integrable (M.X j p) μ :=
    Integrable.of_mem_Icc (-Mbar) Mbar (hA.X_measurable j p).aemeasurable
      ((hA.X_bound j p).mono fun v hv => abs_le.mp hv)
  have hc (j : Fin J) (p : Fin P) : Integrable (fun v => M.β j p * M.X j p v) μ :=
    (hi j p).const_mul _
  have hr (j : Fin J) : Integrable (fun v => ∑ p,M.β j p*M.X j p v) μ :=
    integrable_finsetSum _ (fun p _ => hc j p)
  have hz : Integrable Z μ := integrable_finsetSum _ (fun j _ => hr j)
  have hEZ : (∫ v, Z v ∂μ) = ∑ j, ∑ p, M.β j p * ∫ v, M.X j p v ∂μ := by
    unfold Z
    rw [integral_finsetSum _ (fun j _ => hr j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finsetSum _ (fun p _ => hc j p)]
    simp only [integral_const_mul]
  have H : M.taOrder μ = K + ∑ j, ∑ p, M.β j p * ∫ v, M.X j p v ∂μ := by
    unfold Model.taOrder
    simp_rw [E]
    rw [integral_add (integrable_const K) hz,hEZ]
    simp
  rw [E,H]
  simp only [Model.centredSum,mul_sub,Finset.sum_sub_distrib,Z]
  ring

#print axioms stock_sum_centering
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)

include hA in
theorem centred_square_integral :
    (Integrable (fun ω => (M.centredSum μ ω)^2) μ) ∧
    (∫ ω, (M.centredSum μ ω)^2 ∂μ) =
      ∑ j, ∑ p, (M.β j p)^2 * variance (M.X j p) μ := by
  let V := Fin J × Fin P
  let X (q : V) := M.X q.1 q.2
  let b (q : V) := M.β q.1 q.2
  let Y (q : V) (ω : Ω) := b q * (X q ω - ∫ w, X q w ∂μ)
  have hX (q : V) : MemLp (X q) 2 μ := by
    refine memLp_of_bounded (a := -Mbar) (b := Mbar) ?_ (hA.X_measurable q.1 q.2).aestronglyMeasurable 2
    exact (hA.X_bound q.1 q.2).mono fun v hv => abs_le.mp hv
  have hY (q : V) : MemLp (Y q) 2 μ :=
    ((hX q).sub (memLp_const _)).const_mul _
  have E : M.centredSum μ = ∑ q, Y q := by
    funext w
    simp only [Finset.sum_apply]
    change M.centredSum μ w = ∑ q : Fin J × Fin P, Y q w
    rw [Fintype.sum_prod_type]
    rfl
  have hI (q : V) : (∫ w, Y q w ∂μ) = 0 := by
    dsimp [Y]
    rw [integral_const_mul, integral_sub ((hX q).integrable (by norm_num)) (integrable_const _)]
    simp
  have hi : (∫ w, M.centredSum μ w ∂μ) = 0 := by
    rw [E]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun q _ => (hY q).integrable (by norm_num))]
    simp only [hI,Finset.sum_const_zero]
  have hZ : MemLp (M.centredSum μ) 2 μ := by
    rw [E]
    exact memLp_finsetSum' _ (fun q _ => hY q)
  refine ⟨hZ.integrable_sq,?_⟩
  have hind : iIndepFun Y μ :=
    hA.X_indep.comp (fun q y => b q*(y - ∫ w, X q w ∂μ))
      (fun q => measurable_const.mul (measurable_id.sub_const _))
  have hs : variance (∑ q, Y q) μ = ∑ q, variance (Y q) μ :=
    IndepFun.variance_sum (fun q _ => hY q)
      (fun i _ j _ hij => hind.indepFun hij)
  rw [← variance_of_integral_eq_zero hZ.aemeasurable hi, E, hs, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  dsimp [Y,b,X]
  rw [variance_const_mul, variance_sub_const (hX (j,p)).aestronglyMeasurable]

#print axioms centred_square_integral
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA hb in
theorem region_two_measurable : MeasurableSet (M.region2 μ) := by
  have b (j : Fin J) : Measurable (M.baseStock j) := by
    have H : M.baseStock j = fun w => M.meanShift j w + M.noiseQuantile j :=
      funext fun w => (stock_support_and_shift M hA hb j w).2
    rw [H]
    unfold Model.meanShift
    exact (measurable_const.add (Finset.measurable_sum _ fun p _ =>
      measurable_const.mul (hA.X_measurable j p))).add_const _
  have s (j : Fin J) : Measurable (M.meanShift j) := by
    unfold Model.meanShift
    exact measurable_const.add (Finset.measurable_sum _ (fun p _ =>
      measurable_const.mul (hA.X_measurable j p)))
  have d (j : Fin J) : Measurable (M.densAtBase j) :=
    (hA.f_measurable j).comp ((b j).sub (s j))
  have r (j : Fin J) : Measurable (M.r j) :=
    measurable_const.div (measurable_const.mul (d j))
  have c (j : Fin J) : Measurable (M.sEch j) := (b j).add (measurable_const.mul (r j))
  have m : Measurable M.mMin := Measurable.iInf (fun j => (c j).div (r j))
  exact (measurableSet_lt
    (Finset.measurable_sum _ fun j _ => (c j).sub (m.mul (r j))) measurable_const).inter
    (measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ => c j))

include hA hb in
theorem region_two_quad_pointwise [IsProbabilityMeasure μ] (hJ : 0 < J)
    (ω : Ω) (hω : ω ∈ M.region2 μ) :
    (∑ j, (M.taAlloc (M.taOrder μ) ω j - M.baseStock j ω)^2/(2*M.pc j))
      ≤ (M.α^3 / (2*M.tMin*J)) * (M.centredSum μ ω)^2 := by
  have d (j : Fin J) := densAtBase_mem_bounds M hA hb j ω
  have hd (j : Fin J) : 0 < M.densAtBase j ω := (hA.ℓ_pos j).trans_le (d j).1
  obtain ⟨hl,hh⟩ := hω
  have ha := allocation_in_full_active_interval M ω hJ hb hd (M.taOrder μ) hl hh
  have hc := stock_sum_centering M hA hb ω
  have hdif (j : Fin J) :
      M.taAlloc (M.taOrder μ) ω j - M.baseStock j ω =
      -(M.centredSum μ ω / (∑ i,M.r i ω) * M.r j ω) := by
    rw [ha,hc]
    ring
  calc
    _ = ((∑ j,(M.r j ω)^2/(2*M.pc j)) / (∑ j,M.r j ω)^2) * (M.centredSum μ ω)^2 := by
      simp only [hdif,neg_sq,div_mul_eq_mul_div,Finset.sum_div,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (region_two_coeff_bound M hA hb ω hJ d) (sq_nonneg _)

include hA hb in
theorem A25_full [IsProbabilityMeasure μ] (hJ : 1 ≤ J) :
    ∫ ω in M.region2 μ, ∑ j, (M.taAlloc (M.taOrder μ) ω j - M.baseStock j ω) ^ 2 / (2 * M.pc j) ∂μ
        ≤ M.α ^ 3 / (2 * M.tMin * J) * ∑ j, ∑ p, M.β j p ^ 2 * variance (M.X j p) μ ∧
      M.α ^ 3 / (2 * M.tMin * J) * ∑ j, ∑ p, M.β j p ^ 2 * variance (M.X j p) μ
        ≤ M.α ^ 3 * P * Bbar ^ 2 * σbar ^ 2 / (2 * M.tMin) := by
  let L : ℝ := M.α^3 / (2*M.tMin*J)
  let f (ω : Ω) := ∑ j,(M.taAlloc (M.taOrder μ) ω j - M.baseStock j ω)^2/(2*M.pc j)
  let g (ω : Ω) := L * (M.centredSum μ ω)^2
  obtain ⟨hint,hvan⟩ := centred_square_integral M hA
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  have htc (j : Fin J) : 0 < M.tc j := one_div_pos.mpr (mul_pos (hb j) (hA.ℓ_pos j))
  obtain ⟨j,hj⟩ := exists_eq_ciInf_of_finite (f := fun j => M.tc j)
  have ht : 0 < M.tMin := by
    unfold Model.tMin
    rw [← hj]
    exact htc j
  have hα : 0 ≤ M.α :=
    (div_nonneg ((hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)) (hA.ℓ_pos j).le).trans
      (le_ciSup (Set.finite_range (fun j => M.u j / M.ℓ j)).bddAbove j)
  have hn : 0 ≤ L := by dsimp [L]; positivity
  have hi : Integrable g μ := hint.const_mul L
  have hpc (i : Fin J) : 0 ≤ M.pc i := by
    unfold Model.pc
    exact div_nonneg zero_le_one (mul_nonneg (hb i).le ((hA.ℓ_pos i).le.trans (hA.ℓ_le_u i)))
  have hfg : f ≤ᵐ[μ.restrict (M.region2 μ)] g :=
    (ae_restrict_iff' (region_two_measurable M hA hb)).2
      (.of_forall fun ω hw => region_two_quad_pointwise M hA hb hJ ω hw)
  constructor
  · calc
      _ = ∫ ω in M.region2 μ, f ω ∂μ := rfl
      _ ≤ ∫ ω in M.region2 μ, g ω ∂μ := integral_mono_of_nonneg
        (.of_forall fun ω => Finset.sum_nonneg fun i _ =>
          div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hpc i))) hi.restrict hfg
      _ ≤ ∫ ω, g ω ∂μ :=
        setIntegral_le_integral hi (.of_forall fun _ => mul_nonneg hn (sq_nonneg _))
      _ = _ := by dsimp [g,L]; rw [integral_const_mul,hvan]
  · have H (j : Fin J) (p : Fin P) : (M.β j p)^2 * variance (M.X j p) μ ≤ Bbar^2*σbar^2 := by
      have hh := hA.β_le j p
      have E : (M.β j p)^2 ≤ Bbar^2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
      exact mul_le_mul E (hA.X_variance j p) (variance_nonneg _ _) (sq_nonneg _)
    have E : (∑ j,∑ p,(M.β j p)^2 * variance (M.X j p) μ) ≤ (J:ℝ)*P*(Bbar^2*σbar^2) := by
      calc
        _ ≤ ∑ _j : Fin J, ∑ _p : Fin P, Bbar^2*σbar^2 :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun p _ => H j p))
        _ = _ := by simp [mul_assoc]
    calc
      _ ≤ L*((J:ℝ)*P*(Bbar^2*σbar^2)) := mul_le_mul_of_nonneg_left E hn
      _ = _ := by dsimp [L]; field_simp [hJ'.ne',ht.ne'] <;> ring

#print axioms region_two_measurable
#print axioms region_two_quad_pointwise
#print axioms A25_full
end TaylorInv

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA in
theorem density_le_uniform (j : Fin J) (e : ℝ) : M.f j e ≤ M.u j := by
  by_cases h : e ∈ Set.Icc (M.lo j) (M.hi j)
  · exact (hA.f_mem j e h).2
  · rw [hA.f_zero_off j e h]
    exact (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)

include hA in
theorem cdf_increment_bound (j : Fin J) (ω : Ω) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ M.condCDF j ω y - M.condCDF j ω x ∧
    M.condCDF j ω y - M.condCDF j ω x ≤ M.u j * (y-x) := by
  let c := M.meanShift j ω
  let I := Set.Ioc (x-c) (y-c)
  have hc : x-c ≤ y-c := sub_le_sub_right hxy c
  have hf := density_integrable M hA j
  have E : M.condCDF j ω y - M.condCDF j ω x = ∫ e in I, M.f j e := by
    unfold Model.condCDF
    rw [intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
      intervalIntegral.integral_of_le hc]
  rw [E]
  refine ⟨integral_nonneg (density_nonnegative M hA j),?_⟩
  have hI : volume I ≠ ⊤ := by simp [I,Real.volume_Ioc]
  calc
    _ ≤ ∫ _ in I, M.u j := integral_mono hf.integrableOn (integrableOn_const hI)
      (density_le_uniform M hA j)
    _ = _ := by
      simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,I,Real.volume_Ioc,smul_eq_mul]
      rw [show y-c-(x-c)=y-x by ring, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy),mul_comm]

include hA in
theorem cdf_continuous (j : Fin J) (ω : Ω) : Continuous (M.condCDF j ω) := by
  have hu : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  let C : ℝ≥0 := ⟨M.u j,hu⟩
  apply LipschitzWith.continuous (K := C)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_total x y with h | h
  · obtain ⟨hn,H⟩ := cdf_increment_bound M hA j ω h
    simp only [Real.dist_eq]
    change |M.condCDF j ω x - M.condCDF j ω y| ≤ (C : ℝ) * |x-y|
    rw [abs_sub_comm (M.condCDF j ω x),abs_of_nonneg hn,abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact H
  · obtain ⟨hn,H⟩ := cdf_increment_bound M hA j ω h
    simp only [Real.dist_eq]
    change |M.condCDF j ω x - M.condCDF j ω y| ≤ (C : ℝ) * |x-y|
    rw [abs_of_nonneg hn,abs_of_nonneg (sub_nonneg.mpr h)]
    exact H

include hA hb in
theorem cdf_at_base_exact (j : Fin J) (ω : Ω) : M.condCDF j ω (M.baseStock j ω) = M.critFrac j := by
  let A : Set ℝ := {z | M.critFrac j ≤ M.condCDF j ω z}
  let l := M.meanShift j ω + M.lo j
  have hq := critFrac_pos_le_one M hA hb j
  have hne : A.Nonempty := ⟨M.meanShift j ω+M.hi j, by
    change M.critFrac j ≤ M.condCDF j ω (M.meanShift j ω+M.hi j)
    rw [cdf_at_upper M hA]
    exact hq.2⟩
  have hbd : BddBelow A := ⟨l,fun z hz => by
    by_contra! h
    change M.critFrac j ≤ M.condCDF j ω z at hz
    rw [cdf_below_lower M hA j ω z h] at hz
    exact hq.1.not_ge hz⟩
  have hcl : IsClosed A := isClosed_le continuous_const (cdf_continuous M hA j ω)
  let s := M.baseStock j ω
  have hl : M.critFrac j ≤ M.condCDF j ω s := hcl.csInf_mem hne hbd
  refine le_antisymm ?_ hl
  by_contra! H
  let gap := M.condCDF j ω s - M.critFrac j
  have hgap : 0 < gap := sub_pos.mpr H
  have hu : 0 ≤ M.u j := (hA.ℓ_pos j).le.trans (hA.ℓ_le_u j)
  let δ := gap/(M.u j+1)
  have hδ : 0 < δ := div_pos hgap (by positivity)
  have he : gap = M.u j*δ + δ := by
    dsimp [δ]
    field_simp [show M.u j+1 ≠ 0 by positivity]
    <;> ring
  have B := (cdf_increment_bound M hA j ω (show s-δ ≤ s by linarith)).2
  have hs : s-δ ∈ A := by
    change M.critFrac j ≤ M.condCDF j ω (s-δ)
    change M.condCDF j ω s - M.critFrac j = _ at he
    rw [show s-(s-δ)=δ by ring] at B
    linarith only [B,he,hδ]
  have F : s ≤ s-δ := csInf_le hbd hs
  linarith

#print axioms cdf_at_base_exact
end TaylorInv

open MeasureTheory

namespace InventoryCost

theorem upper_triangle (a b e : ℝ) (hab : a ≤ b) :
    max (e-b) 0-max (e-a) 0 + (if a<e then b-a else 0) =
      (Set.Ioc a b).indicator (fun x => b-x) e := by
  by_cases h : a<e
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h.le)]
    by_cases he : e≤b
    · rw [max_eq_right (sub_nonpos.mpr he),Set.indicator_of_mem (show e ∈ Set.Ioc a b from ⟨h,he⟩)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge he)),Set.indicator_of_notMem]
      · ring
      · exact fun E => he E.2
  · have H : e≤a := le_of_not_gt h
    rw [if_neg h,max_eq_right (sub_nonpos.mpr H),max_eq_right (sub_nonpos.mpr (H.trans hab)),
      Set.indicator_of_notMem]
    · ring
    · exact fun E => h E.1

theorem lower_triangle (a b e : ℝ) (hab : b ≤ a) :
    max (e-b) 0-max (e-a) 0 + (if a<e then b-a else 0) =
      (Set.Ioc b a).indicator (fun x => x-b) e := by
  by_cases h : a<e
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h.le),
      max_eq_left (sub_nonneg.mpr (hab.trans h.le)),Set.indicator_of_notMem]
    · ring
    · exact fun E => h.not_ge E.2
  · have H : e≤a := le_of_not_gt h
    rw [if_neg h,max_eq_right (sub_nonpos.mpr H)]
    by_cases he : b<e
    · rw [max_eq_left (sub_nonneg.mpr he.le),Set.indicator_of_mem (show e ∈ Set.Ioc b a from ⟨he,H⟩)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt he)),Set.indicator_of_notMem]
      · ring
      · exact fun E => he E.1

theorem bound_triangle (f : ℝ → ℝ) (hf : Integrable f) (a b u : ℝ) (hab : a ≤ b)
    (hf₀ : ∀ e, 0 ≤ f e) (hf₁ : ∀ e, f e ≤ u) (descending : Bool) :
    let k (e : ℝ) := if descending then b-e else e-a
    0 ≤ (∫ e in Set.Ioc a b, k e * f e) ∧
      (∫ e in Set.Ioc a b, k e * f e) ≤ u*(b-a)^2/2 := by
  let k (e : ℝ) := if descending then b-e else e-a
  have hk : Continuous k := by unfold k; split <;> fun_prop
  have hk₀ (e : ℝ) (he : e ∈ Set.Ioc a b) : 0 ≤ k e := by
    unfold k
    split <;> exact sub_nonneg.mpr (by first | exact he.2 | exact he.1.le)
  have hi : IntervalIntegrable (fun e => f e * k e) volume a b :=
    hf.intervalIntegrable.mul_continuousOn hk.continuousOn
  have hi' : IntegrableOn (fun e => k e * f e) (Set.Ioc a b) := by
    simpa [mul_comm] using hi.1
  have hg : IntervalIntegrable (fun e => u*k e) volume a b :=
    (continuous_const.mul hk).intervalIntegrable _ _
  have E : (∫ e in a..b,k e) = (b-a)^2/2 := by
    have hc (z : ℝ) : IntervalIntegrable (fun _ : ℝ => z) volume a b :=
      continuous_const.intervalIntegrable _ _
    have hid : IntervalIntegrable (fun e : ℝ => e) volume a b :=
      continuous_id.intervalIntegrable _ _
    unfold k
    split
    · rw [intervalIntegral.integral_sub (hc _) hid,intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring
    · rw [intervalIntegral.integral_sub hid (hc _),intervalIntegral.integral_const,integral_id]
      simp only [smul_eq_mul]
      ring
  change 0 ≤ (∫ e in Set.Ioc a b,k e*f e) ∧
    (∫ e in Set.Ioc a b,k e*f e) ≤ u*(b-a)^2/2
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun e he => mul_nonneg (hk₀ e he) (hf₀ e)),?_⟩
  calc
    _ ≤ ∫ e in Set.Ioc a b,u*k e := setIntegral_mono_on hi' hg.1 measurableSet_Ioc
      (fun e he => by simpa [mul_comm] using mul_le_mul_of_nonneg_right (hf₁ e) (hk₀ e he))
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const_mul,E]
      ring

#print axioms upper_triangle
#print axioms lower_triangle
#print axioms bound_triangle
end InventoryCost

open MeasureTheory ProbabilityTheory

namespace TaylorInv

variable {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
variable (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
variable (hb : ∀ j, 0 < M.b j + M.h' j)

include hA in
theorem mul_density_integrable (j : Fin J) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun e => g e * M.f j e) := by
  let I := Set.Icc (M.lo j) (M.hi j)
  have hI : MeasurableSet I := measurableSet_Icc
  have H := ((density_integrable M hA j).integrableOn :
    IntegrableOn (M.f j) I).mul_continuousOn hg.continuousOn isCompact_Icc
  have E : I.indicator (fun e => M.f j e * g e) = (fun e => g e * M.f j e) := by
    funext e
    by_cases h : e ∈ I
    · simp [Set.indicator_of_mem h,mul_comm]
    · simp [Set.indicator_of_notMem h,hA.f_zero_off j e h]
  rw [← E]
  exact H.integrable_indicator hI

include hA hb in
theorem newsvendor_quadratic (j : Fin J) (ω : Ω) (z : ℝ) :
    let s := M.baseStock j ω
    0 ≤ M.newsvendor j ω z - M.newsvendor j ω s ∧
      M.newsvendor j ω z - M.newsvendor j ω s ≤ (z-s)^2/(2*M.pc j) := by
  let c := M.meanShift j ω
  let s := M.baseStock j ω
  let a := s-c
  let b := z-c
  let q := M.b j+M.h' j
  let f := M.f j
  let h (t e : ℝ) := max (e-t) 0
  let I := Set.Ioi a
  let tail : ℝ := ∫ e in I, f e
  have hq : 0 < q := hb j
  have hu : 0 < M.u j := (hA.ℓ_pos j).trans_le (hA.ℓ_le_u j)
  have hf : Integrable f := density_integrable M hA j
  have hi (t : ℝ) : Integrable (fun e => h t e * f e) :=
    mul_density_integrable M hA j _ (by unfold h; fun_prop)
  have hg (w : ℝ) :
      Integrable (fun e => (M.h' j * max (w-(c+e)) 0 + M.b j * max (c+e-w) 0)*f e) :=
    mul_density_integrable M hA j _ (by fun_prop)
  have htail : tail = 1 - M.critFrac j := by
    have H := integral_add_compl (s := Set.Iic a) measurableSet_Iic hf
    have Ha : (∫ e in Set.Iic a, f e) = M.critFrac j := cdf_at_base_exact M hA hb j ω
    rw [Ha,Set.compl_Iic] at H
    change M.critFrac j + tail = ∫ e, M.f j e at H
    rw [hA.f_integral j] at H
    linarith
  have cht : M.h' j = q*tail := by
    rw [htail]
    unfold Model.critFrac
    change M.h' j = q*(1-M.b j/q)
    field_simp [hq.ne']
    dsimp [q]
    ring
  let L (e : ℝ) := I.indicator (fun _ => b-a) e
  let R (e : ℝ) := (h b e-h a e)+L e
  have hL : Integrable (fun e => L e*f e) := by
    have H := (hf.const_mul (b-a)).integrableOn.integrable_indicator (s := I) measurableSet_Ioi
    have E : (fun e => L e*f e) = I.indicator (fun e => (b-a)*f e) := by
      funext e
      by_cases he : e ∈ I <;> simp [L,he]
    rw [E]
    exact H
  have HL : (∫ e, L e*f e) = (b-a)*tail := by
    have E : (fun e => L e*f e) = I.indicator (fun e => (b-a)*f e) := by
      funext e
      by_cases he : e ∈ I <;> simp [L,he]
    rw [E, integral_indicator measurableSet_Ioi,integral_const_mul]
  have HD : M.newsvendor j ω z - M.newsvendor j ω s = q * ∫ e, R e*f e := by
    have hsplit (w : ℝ) : M.newsvendor j ω w =
        ∫ e, (M.h' j*(w-(c+e)) + q*h (w-c) e)*f e := by
      unfold Model.newsvendor
      apply integral_congr_ae
      filter_upwards with e
      dsimp [h,q,c,f]
      have E : max (w-(M.meanShift j ω+e)) 0 =
          w-(M.meanShift j ω+e) + max (M.meanShift j ω+e-w) 0 := by
        by_cases H : w ≤ M.meanShift j ω+e
        · rw [max_eq_right (sub_nonpos.mpr H),max_eq_left (sub_nonneg.mpr H)]
          ring
        · have H' := le_of_not_ge H
          rw [max_eq_left (sub_nonneg.mpr H'),max_eq_right (sub_nonpos.mpr H')]
          ring
      rw [E,show e-(w-M.meanShift j ω)=M.meanShift j ω+e-w by ring]
      ring
    have hval (w : ℝ) : M.newsvendor j ω w =
        (∫ e, (M.h' j*(w-(c+e)))*f e) + q*(∫ e,h (w-c) e*f e) := by
      rw [hsplit]
      have H := mul_density_integrable M hA j (fun e => M.h' j*(w-(c+e))) (by fun_prop)
      have E : (fun e => (M.h' j*(w-(c+e)) + q*h (w-c) e)*f e) =
          (fun e => (M.h' j*(w-(c+e)))*f e) +
          (fun e => q*(h (w-c) e*f e)) := by
        funext e
        simp only [Pi.add_apply]
        ring
      rw [E,integral_add' H ((hi (w-c)).const_mul q),integral_const_mul]
    have Hconst : (∫ e,(M.h' j*(z-(c+e)))*f e) - (∫ e,(M.h' j*(s-(c+e)))*f e)
        = M.h' j*(z-s) := by
      have HB (w : ℝ) := mul_density_integrable M hA j (fun e => M.h' j*(w-(c+e))) (by fun_prop)
      rw [← integral_sub (HB z) (HB s)]
      calc
        _ = ∫ e, (M.h' j*(z-s))*f e := by apply integral_congr_ae; filter_upwards with e; ring
        _ = _ := by rw [integral_const_mul]; change M.h' j*(z-s)*(∫ e,M.f j e)=_; rw [hA.f_integral j,mul_one]
    rw [hval,hval]
    have HR : (∫ e, R e*f e) =
        (∫ e,h b e*f e) - (∫ e,h a e*f e) + (b-a)*tail := by
      have E : (fun e => R e*f e) =
          ((fun e => h b e*f e) - (fun e => h a e*f e)) + fun e => L e*f e := by
        funext e
        simp only [Pi.add_apply,Pi.sub_apply,R]
        ring
      rw [E,integral_add' ((hi b).sub (hi a)) hL,integral_sub' (hi b) (hi a),HL]
    rw [HR]
    change _ + q*(∫ e,h b e*f e) - (_ + q*(∫ e,h a e*f e)) = _
    have E : b-a=z-s := by dsimp [a,b]; ring
    rw [E]
    calc
      _ = ((∫ e,(M.h' j*(z-(c+e)))*f e) - (∫ e,(M.h' j*(s-(c+e)))*f e)) +
          q*((∫ e,h b e*f e) - (∫ e,h a e*f e)) := by ring
      _ = _ := by rw [Hconst,cht]; ring
  have HR : 0 ≤ (∫ e,R e*f e) ∧ (∫ e,R e*f e) ≤ M.u j*(b-a)^2/2 := by
    have P := density_nonnegative M hA j
    have U := density_le_uniform M hA j
    have EL (e : ℝ) : L e = if a<e then b-a else 0 := by
      by_cases he : a<e <;> simp [L,I,he]
    have move {d g : ℝ} (k : ℝ → ℝ)
        (he : ∀ e, R e = (Set.Ioc d g).indicator k e) :
        (∫ e,R e*f e) = ∫ e in Set.Ioc d g,k e*f e := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with e
      rw [he e]
      by_cases H : e ∈ Set.Ioc d g <;> simp [H]
    rcases le_total a b with hab|hab
    · rw [move (fun e => b-e) (fun e => by simp only [R,h,EL]; exact InventoryCost.upper_triangle a b e hab)]
      exact InventoryCost.bound_triangle f hf a b _ hab P U true
    · rw [move (fun e => e-b) (fun e => by simp only [R,h,EL]; exact InventoryCost.lower_triangle a b e hab)]
      simpa only [Bool.false_eq_true,if_false,← neg_sub b a,neg_sq] using InventoryCost.bound_triangle f hf b a _ hab P U false
  change 0 ≤ M.newsvendor j ω z - M.newsvendor j ω s ∧
    M.newsvendor j ω z - M.newsvendor j ω s ≤ (z-s)^2/(2*M.pc j)
  rw [HD]
  refine ⟨mul_nonneg hq.le HR.1,?_⟩
  have E : b-a=z-s := by dsimp [a,b]; ring
  rw [E] at HR
  calc
    _ ≤ q*(M.u j*(z-s)^2/2) := mul_le_mul_of_nonneg_left HR.2 hq.le
    _ = _ := by
      unfold Model.pc
      change q*(M.u j*(z-s)^2/2)=(z-s)^2/(2*(1/(q*M.u j)))
      field_simp [hq.ne',hu.ne']
      <;> ring

#print axioms newsvendor_quadratic
end TaylorInv

open MeasureTheory ProbabilityTheory

namespace TaylorInv

theorem A30_full {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j) :
    ∀ᵐ ω ∂μ, ω ∈ M.region2 μ →
      |M.costTAGiven μ ω - M.costAFGiven ω|
        ≤ 2*M.h₀*|M.centredSum μ ω| + M.α^3/(2*M.tMin*J)*|M.centredSum μ ω|^2 := by
  apply Filter.Eventually.of_forall
  intro ω hω
  obtain ⟨hl,hh⟩ := hω
  by_cases he : J=0
  · subst J
    simp at hl hh
    exact (lt_asymm hl hh).elim
  have hJ : 0 < J := Nat.pos_of_ne_zero he
  letI : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  let cap := M.taOrder μ
  let x := M.taAlloc cap ω
  let s := fun j => M.baseStock j ω
  let r := fun j => M.r j ω
  let T := ∑ j,r j
  have d (j : Fin J) := densAtBase_mem_bounds M hA hb j ω
  have hd (j : Fin J) : 0 < M.densAtBase j ω := (hA.ℓ_pos j).trans_le (d j).1
  have H := allocation_in_full_active_interval M ω hJ hb hd cap hl hh
  have hT : 0 < T := Finset.sum_pos (fun j _ => allocation_r_pos M ω hb hd j) Finset.univ_nonempty
  have HX : (∑ j,x j) = cap := by
    change x = _ at H
    rw [H]
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
    change (∑ j,s j) - ((∑ j,s j)-cap)/T*T=cap
    field_simp [hT.ne']
    <;> ring
  have Hdelta : M.costTAGiven μ ω - M.costAFGiven ω =
      ∑ j, (M.newsvendor j ω (x j)-M.newsvendor j ω (s j)) := by
    unfold Model.costTAGiven Model.costAFGiven Model.cost
    change M.h₀*(cap-∑ j,x j) + (∑ j,M.newsvendor j ω (x j)) -
      (M.h₀*((∑ j,s j)-∑ j,s j) + (∑ j,M.newsvendor j ω (s j))) = _
    rw [HX,sub_self,sub_self,mul_zero,zero_add,zero_add,Finset.sum_sub_distrib]
  have Hr (j : Fin J) := newsvendor_quadratic M hA hb j ω (x j)
  have hn : 0 ≤ M.costTAGiven μ ω - M.costAFGiven ω := by
    rw [Hdelta]
    exact Finset.sum_nonneg (fun j _ => (Hr j).1)
  have hp := region_two_quad_pointwise M hA hb hJ ω ⟨hl,hh⟩
  rw [abs_of_nonneg hn,Hdelta,sq_abs]
  calc
    _ ≤ ∑ j,(x j-s j)^2/(2*M.pc j) := Finset.sum_le_sum (fun j _ => (Hr j).2)
    _ ≤ M.α^3/(2*M.tMin*J)*(M.centredSum μ ω)^2 := hp
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hA.h₀_nonneg) (abs_nonneg _))

#print axioms A30_full
end TaylorInv

open MeasureTheory ProbabilityTheory TaylorInv

theorem solution {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (hb : ∀ j, 0 < M.b j + M.h' j) :
    ∀ᵐ ω ∂μ, ω ∈ M.region2 μ →
      |M.costTAGiven μ ω - M.costAFGiven ω|
        ≤ 2 * M.h₀ * |M.centredSum μ ω| + M.α ^ 3 / (2 * M.tMin * J) * |M.centredSum μ ω| ^ 2 :=
  A30_full M hA hb

#print axioms solution
