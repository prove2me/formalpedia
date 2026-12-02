-- Prove2me | solution 1 for UnknownLoads.Coxian.proposition_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:54:30.982038+00:00
-- url     : https://prove2.me/submissions/52432d17-8f67-4c09-ae4b-085dd0444894

import Mathlib
import Definitions.hex_ab.hex_93.Def_UnknownLoads_Coxian_Model
import Definitions.hex_fb.hex_3d.Def_UnknownLoads_Coxian_Construction
import Definitions.hex_bf.hex_6e.Def_UnknownLoads_Coxian_NicePaths
import Theorems.hex_e4.hex_0a.Thm_UnknownLoads_Coxian_relCompactLipLimits_of_asymp_lipschitz
import Theorems.hex_9a.hex_a3.Thm_UnknownLoads_Coxian_poisson_fslln

-- ===== B_Basic =====

open MeasureTheory Filter Topology

namespace UnknownLoads.Coxian

lemma single_le_total {r : ℕ} (ν : Profile r) (m : Fin r) : ν m ≤ total ν := by
  unfold total
  exact Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

lemma mem_lowProfiles {r i : ℕ} {ν : Profile r} : ν ∈ lowProfiles r i ↔ total ν < i := by
  unfold lowProfiles
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun m => lt_of_le_of_lt (single_le_total ν m) h, h⟩

lemma lowProfiles_mono {r i j : ℕ} (hij : i ≤ j) : lowProfiles r i ⊆ lowProfiles r j := by
  intro ν hν
  rw [mem_lowProfiles] at hν ⊢
  omega

lemma qOf_le_one {r : ℕ} {s : Profile r → ℝ} (hs : ∀ ν, 0 ≤ s ν) (i : ℕ) : qOf s i ≤ 1 := by
  unfold qOf
  have : 0 ≤ ∑ ν ∈ lowProfiles r i, s ν := Finset.sum_nonneg (fun ν _ => hs ν)
  linarith

lemma qOf_antitone {r : ℕ} {s : Profile r → ℝ} (hs : ∀ ν, 0 ≤ s ν) {i j : ℕ} (hij : i ≤ j) :
    qOf s j ≤ qOf s i := by
  unfold qOf
  have := Finset.sum_le_sum_of_subset_of_nonneg (lowProfiles_mono (r := r) hij)
    (f := s) (fun ν _ _ => hs ν)
  linarith

lemma qOf_nonneg {r : ℕ} {s : Profile r → ℝ} (hs : InS s) (i : ℕ) : 0 ≤ qOf s i := by
  unfold qOf
  have := sum_le_hasSum (lowProfiles r i) (fun ν _ => (hs.1 ν).1) hs.2
  linarith

lemma qOf_zero {r : ℕ} (s : Profile r → ℝ) : qOf s 0 = 1 := by
  unfold qOf
  have : lowProfiles r 0 = ∅ := by
    ext ν; simp [mem_lowProfiles]
  simp [this]

/-- With finite support, `q(K+1) = 0`. -/
lemma qOf_eq_zero_of_support {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) {j : ℕ} (hj : K + 1 ≤ j) : qOf s j = 0 := by
  unfold qOf
  have : ∑ ν ∈ lowProfiles r j, s ν = 1 := by
    have h : HasSum s (∑ ν ∈ lowProfiles r j, s ν) :=
      hasSum_sum_of_ne_finset_zero (fun ν hν => by
      rw [mem_lowProfiles] at hν
      exact hK ν (by omega))
    exact h.unique hs.2
  linarith

lemma qOf_summable {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) : Summable (fun i : ℕ => qOf s (i + 1)) := by
  apply summable_of_ne_finset_zero (s := Finset.range K)
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  exact qOf_eq_zero_of_support hs hK (by omega)

lemma uMass_eq_sum {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) : uMass s = ∑ i ∈ Finset.range K, qOf s (i + 1) := by
  unfold uMass
  apply tsum_eq_sum
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  exact qOf_eq_zero_of_support hs hK (by omega)

lemma sum_qOf_le_uMass {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) (j : ℕ) :
    ∑ i ∈ Finset.range j, qOf s (i + 1) ≤ uMass s := by
  unfold uMass
  exact (qOf_summable hs hK).sum_le_tsum _ (fun i _ => qOf_nonneg hs _)

/-- `u ≥ h q(h)`. -/
lemma mul_qOf_le_uMass {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hK : ∀ ν, K < total ν → s ν = 0) (h : ℕ) : (h : ℝ) * qOf s h ≤ uMass s := by
  refine le_trans ?_ (sum_qOf_le_uMass hs hK h)
  have : ∀ i ∈ Finset.range h, qOf s h ≤ qOf s (i + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    exact qOf_antitone (fun ν => (hs.1 ν).1) (by omega)
  calc (h : ℝ) * qOf s h = ∑ i ∈ Finset.range h, qOf s h := by simp
    _ ≤ _ := Finset.sum_le_sum this

lemma floorDelta_le {Δ : ℕ} (hΔ : 1 ≤ Δ) (x : ℝ) : (floorDelta Δ x : ℝ) ≤ x := by
  unfold floorDelta
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  push_cast
  have := Int.floor_le (x / Δ)
  calc (Δ : ℝ) * ⌊x / Δ⌋ ≤ Δ * (x / Δ) := by gcongr
    _ = x := by field_simp

lemma lt_floorDelta_add {Δ : ℕ} (hΔ : 1 ≤ Δ) (x : ℝ) : x < (floorDelta Δ x : ℝ) + Δ := by
  unfold floorDelta
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  push_cast
  have := Int.lt_floor_add_one (x / Δ)
  calc x = Δ * (x / Δ) := by field_simp
    _ < Δ * (⌊x / Δ⌋ + 1) := by gcongr
    _ = Δ * ⌊x / Δ⌋ + Δ := by ring

end UnknownLoads.Coxian

-- ===== B_Reindex =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

lemma total_update {r : ℕ} (ν : Profile r) (m : Fin r) (k : ℕ) :
    total (Function.update ν m k) + ν m = total ν + k := by
  unfold total
  rw [Finset.sum_update_of_mem (Finset.mem_univ m)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have : Finset.univ \ {m} = Finset.univ.erase m := by
    ext x; simp
  rw [this]
  ring

lemma total_update_succ {r : ℕ} (ν : Profile r) (m : Fin r) :
    total (Function.update ν m (ν m + 1)) = total ν + 1 := by
  have := total_update ν m (ν m + 1); omega

lemma total_update_pred {r : ℕ} (ν : Profile r) (m : Fin r) (h : 0 < ν m) :
    total (Function.update ν m (ν m - 1)) + 1 = total ν := by
  have := total_update ν m (ν m - 1); omega

lemma total_update_swap {r : ℕ} (ν : Profile r) (m m' : Fin r) (hmm' : m ≠ m') (h : 0 < ν m') :
    total (Function.update (Function.update ν m (ν m + 1)) m' (ν m' - 1)) = total ν := by
  have h1 := total_update_succ ν m
  have h2 := total_update_pred (Function.update ν m (ν m + 1)) m'
    (by rw [Function.update_of_ne hmm'.symm]; exact h)
  rw [Function.update_of_ne hmm'.symm] at h2
  omega

/-- Reindexing for arrivals: `ν ↦ ν - e_{m}` maps `{ν ∈ low K : ν m > 0}` onto `low (K-1)`. -/
lemma sum_arrival_reindex {r : ℕ} (m : Fin r) (K : ℕ) (w F : Profile r → ℝ) :
    ∑ ν ∈ lowProfiles r K, w ν * (if 0 < ν m then F (Function.update ν m (ν m - 1)) else 0) =
      ∑ ν ∈ lowProfiles r (K - 1), w (Function.update ν m (ν m + 1)) * F ν := by
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun ν => Function.update ν m (ν m - 1))
    (fun ν => Function.update ν m (ν m + 1))
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    have := total_update_pred ν m hν.2
    omega
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    have := total_update_succ ν m
    refine ⟨by omega, by simp⟩
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    funext x
    by_cases hx : x = m
    · subst hx; simp; omega
    · simp [Function.update_of_ne hx]
  · intro ν _
    funext x
    by_cases hx : x = m
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    congr 1
    · congr 1
      funext x
      by_cases hx : x = m
      · subst hx; simp; omega
      · simp [Function.update_of_ne hx]

/-- Reindexing for departures: `ν ↦ ν + e_m` maps `low K` onto `{ν ∈ low (K+1) : ν m > 0}`. -/
lemma sum_departure_reindex {r : ℕ} (m : Fin r) (K : ℕ) (w F : Profile r → ℝ) :
    ∑ ν ∈ lowProfiles r K, w ν * F (Function.update ν m (ν m + 1)) =
      ∑ ν ∈ (lowProfiles r (K + 1)).filter (fun ν => 0 < ν m),
        w (Function.update ν m (ν m - 1)) * F ν := by
  symm
  apply Finset.sum_nbij' (fun ν => Function.update ν m (ν m - 1))
    (fun ν => Function.update ν m (ν m + 1))
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    have := total_update_pred ν m hν.2
    omega
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    have := total_update_succ ν m
    refine ⟨by omega, by simp⟩
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    funext x
    by_cases hx : x = m
    · subst hx; simp; omega
    · simp [Function.update_of_ne hx]
  · intro ν _
    funext x
    by_cases hx : x = m
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    congr 1
    congr 1
    funext x
    by_cases hx : x = m
    · subst hx; simp; omega
    · simp [Function.update_of_ne hx]

/-- Reindexing for phase transitions `m → m'`: `ν ↦ ν + e_m - e_{m'}` maps
`{ν ∈ low K : ν m' > 0}` onto `{ν ∈ low K : ν m > 0}`. -/
lemma sum_transition_reindex {r : ℕ} (m m' : Fin r) (hmm' : m ≠ m') (K : ℕ)
    (w F : Profile r → ℝ) :
    ∑ ν ∈ lowProfiles r K, w ν *
        (if 0 < ν m' then F (Function.update (Function.update ν m (ν m + 1)) m' (ν m' - 1))
          else 0) =
      ∑ ν ∈ (lowProfiles r K).filter (fun ν => 0 < ν m),
        w (Function.update (Function.update ν m' (ν m' + 1)) m (ν m - 1)) * F ν := by
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hm'm := hmm'.symm
  apply Finset.sum_nbij' (fun ν => Function.update (Function.update ν m (ν m + 1)) m' (ν m' - 1))
    (fun ν => Function.update (Function.update ν m' (ν m' + 1)) m (ν m - 1))
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    rw [total_update_swap ν m m' hmm' hν.2]
    refine ⟨hν.1, ?_⟩
    rw [Function.update_of_ne hmm', Function.update_self]; omega
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles] at hν
    simp only [Finset.mem_coe, Finset.mem_filter, mem_lowProfiles]
    rw [total_update_swap ν m' m hm'm hν.2]
    refine ⟨hν.1, ?_⟩
    rw [Function.update_of_ne hm'm, Function.update_self]; omega
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    funext x
    by_cases hx : x = m
    · subst hx; simp [Function.update_of_ne hmm']
    · by_cases hx' : x = m'
      · subst hx'; simp [Function.update_of_ne hm'm]; omega
      · simp [Function.update_of_ne hx, Function.update_of_ne hx']
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    funext x
    by_cases hx : x = m
    · subst hx; simp [Function.update_of_ne hmm']; omega
    · by_cases hx' : x = m'
      · subst hx'; simp [Function.update_of_ne hm'm]
      · simp [Function.update_of_ne hx, Function.update_of_ne hx']
  · intro ν hν
    simp only [Finset.mem_coe, Finset.mem_filter] at hν
    congr 1
    congr 1
    funext x
    by_cases hx : x = m
    · subst hx; simp [Function.update_of_ne hmm']
    · by_cases hx' : x = m'
      · subst hx'; simp [Function.update_of_ne hm'm]; omega
      · simp [Function.update_of_ne hx, Function.update_of_ne hx']

end UnknownLoads.Coxian

-- ===== B_Path =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

/-! ### Left limits of càdlàg paths -/

lemma tendsto_leftLim_of_cadlag {f : ℝ → ℝ} (hf : IsCadlagOn f) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto f (𝓝[<] τ) (𝓝 (Function.leftLim f τ)) := by
  obtain ⟨L, hL⟩ := (hf τ hτ.le).2 hτ
  rwa [leftLim_eq_of_tendsto hL]

lemma nat_eq_of_abs_sub_lt_one {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  rw [abs_lt] at h
  rcases lt_trichotomy a b with hab | hab | hab
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith [h.1]
  · exact hab
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hab
    linarith [h.2]

/-- A càdlàg `ℕ`-valued path is constant, equal to its left limit, just before `τ > 0`. -/
lemma nat_cadlag_leftLim {ℓ : ℝ → ℕ} (hℓ : IsCadlagOn (fun t => (ℓ t : ℝ))) {τ : ℝ}
    (hτ : 0 < τ) : ∃ δ > 0, ∀ t ∈ Set.Ioo (τ - δ) τ, ℓ t = Function.leftLim ℓ τ := by
  obtain ⟨L, hL⟩ := (hℓ τ hτ.le).2 hτ
  have hev : ∀ᶠ t in 𝓝[<] τ, |(ℓ t : ℝ) - L| < 1 / 2 := by
    have := Metric.tendsto_nhds.mp hL (1 / 2) (by norm_num)
    simpa [Real.dist_eq] using this
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεP⟩ := hev
  set m := ℓ (τ - ε / 2) with hm
  have hconst : ∀ t ∈ Set.Ioo (τ - ε) τ, ℓ t = m := by
    intro t ht
    have h1 := hεP (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      ht.2
    have h2 := hεP (y := τ - ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (show τ - ε / 2 < τ by linarith)
    apply nat_eq_of_abs_sub_lt_one
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  refine ⟨ε, hε, fun t ht => ?_⟩
  rw [hconst t ht]
  symm
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT (show τ - ε < τ by linarith)] with x hx
  exact (hconst x hx).symm

/-! ### Integrality -/

/-- `x` is an integer. -/
def IsZ (x : ℝ) : Prop := ∃ z : ℤ, x = z

lemma IsZ.add {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩

lemma IsZ.sub {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩

lemma IsZ.zero : IsZ 0 := ⟨0, by simp⟩

lemma IsZ.nat (k : ℕ) : IsZ (k : ℝ) := ⟨k, by simp⟩

lemma IsZ.sum {ι : Type*} (F : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ F, IsZ (f i)) :
    IsZ (∑ i ∈ F, f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using IsZ.zero
  | insert a F ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma IsZ.ite {p : Prop} [Decidable p] {x y : ℝ} (hx : IsZ x) (hy : IsZ y) :
    IsZ (if p then x else y) := by
  split_ifs <;> assumption

lemma IsZ.mul_sub_le {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : IsZ ((n : ℝ) * x)) (h : x < 1) :
    x ≤ 1 - 1 / n := by
  obtain ⟨z, hz⟩ := hx
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (z : ℝ) < n := by rw [← hz]; nlinarith
  have h2 : z + 1 ≤ (n : ℤ) := by exact_mod_cast h1
  have h3 : (z : ℝ) + 1 ≤ n := by exact_mod_cast h2
  rw [show 1 - 1 / (n : ℝ) = (n - 1) / n by field_simp, le_div_iff₀ hnpos]
  linarith

section Construction

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

lemma routeInd_mem (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) :
    routeInd P u s ℓ i = 0 ∨ routeInd P u s ℓ i = 1 := by
  unfold routeInd
  split_ifs <;> simp

lemma routeInd_nonneg (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) : 0 ≤ routeInd P u s ℓ i := by
  rcases routeInd_mem u s ℓ i with h | h <;> rw [h] <;> norm_num

lemma routeInd_le_one (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) : routeInd P u s ℓ i ≤ 1 := by
  rcases routeInd_mem u s ℓ i with h | h <;> rw [h] <;> norm_num

lemma isZ_mul_arrivalsA (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (ℓ : ℝ → ℕ) (t : ℝ) (ν : Profile P.r) :
    IsZ ((n : ℝ) * arrivalsA prim n ω s ℓ t ν) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold arrivalsA
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
  apply IsZ.sum
  intro j _
  rcases routeInd_mem (P := P) (prim.U j ω) (leftLimState s (arrivalTime prim n ω j))
    (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν) with h | h
  · rw [h]; exact IsZ.zero
  · rw [h]; exact ⟨1, by simp⟩

lemma isZ_mul_transP (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) :
    IsZ ((n : ℝ) * transP prim n ω s t ν m) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold transP
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
  exact IsZ.nat _

lemma isZ_mul_depD (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) :
    IsZ ((n : ℝ) * depD prim n ω s t ν m) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold depD
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul]
  exact IsZ.nat _

/-- The occupancy states of the `n`-th system take values in `(1/n) ℤ`. -/
lemma solves_isZ (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k) {t : ℝ} (ht : 0 ≤ t) (ν : Profile P.r) :
    IsZ ((n : ℝ) * s t ν) := by
  rw [h.2.2.2.2.1 t ht ν]
  simp only [mul_add]
  refine ((IsZ.add ?_ ?_).add ?_).add ?_
  · obtain ⟨k, hk⟩ := hs0 ν; exact ⟨k, by rw [hk]; simp⟩
  · unfold arrivalsBar
    rw [mul_sub]
    refine IsZ.sub ?_ (isZ_mul_arrivalsA prim hn ω s ℓ t ν)
    rw [mul_ite, mul_zero]
    exact IsZ.ite (isZ_mul_arrivalsA prim hn ω s ℓ t _) IsZ.zero
  · unfold transBar
    rw [Finset.mul_sum]
    apply IsZ.sum
    intro m _
    split_ifs
    · rw [mul_sub]
      exact (isZ_mul_transP prim hn ω s t _ m).sub (isZ_mul_transP prim hn ω s t ν m)
    · rw [mul_sub, mul_zero]
      exact IsZ.zero.sub (isZ_mul_transP prim hn ω s t ν m)
    · simpa using IsZ.zero
  · unfold depBar
    rw [Finset.mul_sum]
    apply IsZ.sum
    intro m _
    rw [mul_sub]
    exact (isZ_mul_depD prim hn ω s t _ m).sub (isZ_mul_depD prim hn ω s t ν m)

lemma isZ_mul_qOf (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    IsZ ((n : ℝ) * qOf (s t) i) := by
  unfold qOf
  rw [mul_sub, mul_one, Finset.mul_sum]
  exact (IsZ.nat n).sub (IsZ.sum _ _ (fun ν _ => solves_isZ prim hn h hs0 ht ν))

/-! ### Arrival times -/

lemma arrivalTime_pos_le (prim : Primitives P Ω μP) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {t : ℝ}
    (ht : 0 ≤ t) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ arrivalCount prim n ω t) :
    0 < arrivalTime prim n ω k ∧ arrivalTime prim n ω k ≤ t := by
  set S : Set ℝ := {t' : ℝ | 0 ≤ t' ∧ k ≤ arrivalCount prim n ω t'} with hS
  have htS : t ∈ S := ⟨ht, hk⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hle : arrivalTime prim n ω k ≤ t := csInf_le hbdd htS
  refine ⟨?_, hle⟩
  -- right-continuity of the counting path at 0
  have hc := (prim.N (0, 0, 0)).rightContinuous ω 0 le_rfl
  have hpre : (fun x => (prim.N (0, 0, 0)).count x ω) ⁻¹' {(prim.N (0, 0, 0)).count 0 ω} ∈
      𝓝[≥] (0 : ℝ) :=
    hc (IsOpen.mem_nhds (isOpen_discrete _) rfl)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hpre
  have hzero : ∀ x ∈ Set.Ico (0 : ℝ) u, (prim.N (0, 0, 0)).count x ω = 0 := by
    intro x hx
    have := hsub hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
    rw [this, (prim.N (0, 0, 0)).zero]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases P.lam_nonneg.lt_or_eq with hlam | hlam
  · set c : ℝ := (n : ℝ) * P.lam with hc
    have hcpos : 0 < c := mul_pos hnpos hlam
    by_contra hcon
    push Not at hcon
    have hlt : sInf S < u / c := lt_of_le_of_lt hcon (div_pos hu hcpos)
    obtain ⟨x, hxS, hxu⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hlt
    have hcx : c * x ∈ Set.Ico (0 : ℝ) u := by
      refine ⟨mul_nonneg hcpos.le hxS.1, ?_⟩
      rw [lt_div_iff₀ hcpos] at hxu; linarith
    have h0 := hzero _ hcx
    have := hxS.2
    unfold arrivalCount at this
    rw [show (n : ℝ) * P.lam * x = c * x by rw [hc]] at this
    omega
  · exfalso
    unfold arrivalCount at hk
    rw [← hlam, mul_zero, zero_mul, (prim.N (0, 0, 0)).zero] at hk
    omega

/-! ### Routing -/

lemma partialMass_mono (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) :
    Monotone (partialMass P s) := by
  intro a b hab
  unfold partialMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => hs _)

lemma partialMassBelow_mono (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) (j : ℕ) :
    Monotone (partialMassBelow P s j) := by
  intro a b hab
  unfold partialMassBelow
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro k _ _
  split_ifs
  · exact hs _
  · exact le_rfl

lemma intervalI_unique (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) {u : ℝ} {i i' : ℕ}
    (h : u ∈ intervalI P s i) (h' : u ∈ intervalI P s i') : i = i' := by
  unfold intervalI at h h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := partialMass_mono s hs (show i + 1 ≤ i' by omega)
    linarith [h.2, h'.1]
  · have := partialMass_mono s hs (show i' + 1 ≤ i by omega)
    linarith [h.1, h'.2]

lemma intervalJ_unique (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) {j : ℕ} {u : ℝ} {i i' : ℕ}
    (h : u ∈ intervalJ P s j i) (h' : u ∈ intervalJ P s j i') : i = i' := by
  unfold intervalJ at h h'
  split_ifs at h h' with hq
  · have hc : 0 < 1 - qOf s j := by linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := partialMassBelow_mono s hs j (show i + 1 ≤ i' by omega)
      have := div_le_div_of_nonneg_right this hc.le
      linarith [h.2, h'.1]
    · have := partialMassBelow_mono s hs j (show i' + 1 ≤ i by omega)
      have := div_le_div_of_nonneg_right this hc.le
      linarith [h.1, h'.2]
  · simp at h

lemma intervalJ_empty_of_q_eq_one (s : Profile P.r → ℝ) {j i : ℕ} (hq : qOf s j = 1) :
    intervalJ P s j i = ∅ := by
  unfold intervalJ
  rw [if_neg (by rw [hq]; norm_num)]

lemma routeInd_eq_zero_of_high (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ)
    (hq : qOf s (ℓ + P.Δ) < 1) (hi : ℓ + P.Δ ≤ total (P.enum i)) : routeInd P u s ℓ i = 0 := by
  unfold routeInd
  rw [if_neg (by omega), if_neg (by omega), if_neg (by intro h; linarith [h.1])]

lemma routeInd_eq_one_iff (u : ℝ) (s : Profile P.r → ℝ) (ℓ i : ℕ) :
    routeInd P u s ℓ i = 1 ↔
      (total (P.enum i) < ℓ ∧ u ∈ intervalJ P s ℓ i) ∨
      (ℓ ≤ total (P.enum i) ∧ total (P.enum i) < ℓ + P.Δ ∧ qOf s ℓ = 1 ∧
        u ∈ intervalJ P s (ℓ + P.Δ) i) ∨
      (ℓ + P.Δ ≤ total (P.enum i) ∧ qOf s (ℓ + P.Δ) = 1 ∧ u ∈ intervalI P s i) := by
  unfold routeInd
  split_ifs with a b c d e f <;> simp_all <;> omega

lemma routeInd_excl (u : ℝ) (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) (ℓ : ℕ) {i i' : ℕ}
    (hii' : i ≠ i') (h1 : routeInd P u s ℓ i = 1) : routeInd P u s ℓ i' = 0 := by
  have hqmono : qOf s (ℓ + P.Δ) = 1 → qOf s ℓ = 1 := by
    intro h
    have h1 := qOf_antitone hs (show ℓ ≤ ℓ + P.Δ by omega)
    have h2 := qOf_le_one hs ℓ
    linarith
  rcases routeInd_mem u s ℓ i' with h | h
  · exact h
  exfalso
  rw [routeInd_eq_one_iff] at h1 h
  have eJ : ∀ {j k : ℕ}, qOf s j = 1 → u ∈ intervalJ P s j k → False := by
    intro j k hq hu
    rw [intervalJ_empty_of_q_eq_one s hq] at hu
    exact hu
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ <;>
  rcases h with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3⟩
  · exact hii' (intervalJ_unique s hs a2 b2)
  · exact eJ b3 a2
  · exact eJ (hqmono b2) a2
  · exact eJ a3 b2
  · exact hii' (intervalJ_unique s hs a4 b4)
  · exact eJ b2 a4
  · exact eJ (hqmono a2) b2
  · exact eJ a2 b4
  · exact hii' (intervalI_unique s hs a3 b3)

lemma sum_routeInd_le_one (u : ℝ) (s : Profile P.r → ℝ) (hs : ∀ ν, 0 ≤ s ν) (ℓ : ℕ)
    (F : Finset ℕ) : ∑ i ∈ F, routeInd P u s ℓ i ≤ 1 := by
  by_cases h : ∃ i ∈ F, routeInd P u s ℓ i = 1
  · obtain ⟨i, hi, h1⟩ := h
    rw [Finset.sum_eq_single i (fun i' _ hne => routeInd_excl u s hs ℓ (Ne.symm hne) h1)
      (fun h => absurd hi h), h1]
  · push Not at h
    have : ∀ i ∈ F, routeInd P u s ℓ i = 0 := by
      intro i hi
      rcases routeInd_mem u s ℓ i with h' | h'
      · exact h'
      · exact absurd h' (h i hi)
    rw [Finset.sum_eq_zero this]; norm_num

end Construction

end UnknownLoads.Coxian

-- ===== B_Path2 =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

section Construction

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

lemma solves_nonneg {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (ν : Profile P.r) : 0 ≤ s t ν := ((h.1 t ht).1 ν).1

lemma leftLimState_nonneg {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {τ : ℝ} (hτ : 0 < τ)
    (ν : Profile P.r) : 0 ≤ leftLimState s τ ν := by
  unfold leftLimState
  apply ge_of_tendsto (tendsto_leftLim_of_cadlag (h.2.2.1 ν) hτ)
  filter_upwards [Ioo_mem_nhdsLT hτ] with x hx
  exact solves_nonneg h hx.1.le ν

lemma tendsto_qOf_leftLim {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {τ : ℝ} (hτ : 0 < τ)
    (i : ℕ) : Tendsto (fun t => qOf (s t) i) (𝓝[<] τ) (𝓝 (qOf (leftLimState s τ) i)) := by
  unfold qOf
  apply Tendsto.sub tendsto_const_nhds
  apply tendsto_finsetSum
  intro ν _
  exact tendsto_leftLim_of_cadlag (h.2.2.1 ν) hτ

/-- Just before an arrival, at least one of the first `ℓ(τ⁻) + Δ` columns is not full:
`q(s(τ⁻), ℓ(τ⁻) + Δ) ≤ 1 - 1/n`. -/
lemma qOf_leftLim_le {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k) {τ : ℝ} (hτ : 0 < τ) :
    qOf (leftLimState s τ) (Function.leftLim ℓ τ + P.Δ) ≤ 1 - 1 / n := by
  obtain ⟨δ, hδ, hconst⟩ := nat_cadlag_leftLim h.2.2.2.1 hτ
  set L := Function.leftLim ℓ τ
  apply le_of_tendsto (tendsto_qOf_leftLim h hτ (L + P.Δ))
  filter_upwards [Ioo_mem_nhdsLT (show max (τ - δ) 0 < τ by
    apply max_lt <;> linarith)] with t ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht.1.le
  have hℓt : ℓ t = L := hconst t ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩
  have hfl := h.2.2.2.2.2 t ht0
  rw [hℓt] at hfl
  have hu : uMass (s t) < L + P.Δ := by
    have := lt_floorDelta_add P.Δ_pos (uMass (s t))
    rw [← hfl] at this
    exact_mod_cast this
  obtain ⟨K, hK⟩ := h.2.1 t ht0
  have hmul := mul_qOf_le_uMass (h.1 t ht0) hK (L + P.Δ)
  have hLpos : (0 : ℝ) < ((L + P.Δ : ℕ) : ℝ) := by
    have := P.Δ_pos; exact_mod_cast (show 0 < L + P.Δ by omega)
  have hq : qOf (s t) (L + P.Δ) < 1 := by
    by_contra hcon
    push Not at hcon
    have : ((L + P.Δ : ℕ) : ℝ) ≤ ((L + P.Δ : ℕ) : ℝ) * qOf (s t) (L + P.Δ) := by
      nlinarith
    push_cast at this hmul
    linarith
  exact IsZ.mul_sub_le hn (isZ_mul_qOf prim hn h hs0 ht0 _) hq

/-- The total arrivals to any finite family of profiles are at most `𝒩^λ_n(t)/n`. -/
lemma sum_arrivalsA_le {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (G : Finset (Profile P.r)) :
    ∑ ν ∈ G, arrivalsA prim n ω s ℓ t ν ≤ (arrivalCount prim n ω t : ℝ) / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold arrivalsA
  rw [← Finset.mul_sum, Finset.sum_comm]
  rw [one_div, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hnpos.le)
  calc ∑ j ∈ Finset.Icc 1 (arrivalCount prim n ω t), ∑ ν ∈ G,
        routeInd P (prim.U j ω) (leftLimState s (arrivalTime prim n ω j))
          (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν)
      ≤ ∑ j ∈ Finset.Icc 1 (arrivalCount prim n ω t), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hτ := (arrivalTime_pos_le prim hn ω ht hj.1 hj.2).1
        rw [← Finset.sum_image (g := P.enum.symm) (fun x _ y _ hxy => P.enum.symm.injective hxy)]
        exact sum_routeInd_le_one _ _ (leftLimState_nonneg h hτ) _ _
    _ = (arrivalCount prim n ω t : ℝ) := by simp

/-- No arrivals to pools whose total exceeds every threshold `ℓ(τ⁻) + Δ` seen at arrivals. -/
lemma arrivalsA_eq_zero_of_high {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k) {t : ℝ} (ht : 0 ≤ t) (ν : Profile P.r)
    (hhigh : ∀ j, 1 ≤ j → j ≤ arrivalCount prim n ω t →
      Function.leftLim ℓ (arrivalTime prim n ω j) + P.Δ ≤ total ν) :
    arrivalsA prim n ω s ℓ t ν = 0 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold arrivalsA
  rw [Finset.sum_eq_zero, mul_zero]
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hτ := (arrivalTime_pos_le prim hn ω ht hj.1 hj.2).1
  apply routeInd_eq_zero_of_high
  · have := qOf_leftLim_le hn h hs0 hτ
    have : (0 : ℝ) < 1 / n := by positivity
    linarith
  · simpa using hhigh j hj.1 hj.2

lemma transP_eq_zero_of_zero (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) (hν : ν m = 0) :
    transP prim n ω s t ν m = 0 := by
  unfold transP
  simp [hν, (prim.N _).zero]

lemma depD_eq_zero_of_zero (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) (hν : ν m = 0) :
    depD prim n ω s t ν m = 0 := by
  unfold depD
  simp [hν, (prim.N _).zero]

lemma depD_nonneg (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) :
    0 ≤ depD prim n ω s t ν m := by
  unfold depD
  positivity

lemma transP_nonneg (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (ν : Profile P.r) (m : Fin P.r) :
    0 ≤ transP prim n ω s t ν m := by
  unfold transP
  positivity

lemma arrivalsA_nonneg (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (ℓ : ℝ → ℕ) (t : ℝ) (ν : Profile P.r) :
    0 ≤ arrivalsA prim n ω s ℓ t ν := by
  unfold arrivalsA
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun j _ => routeInd_nonneg _ _ _ _)

/-- Weighted sums of the arrival term `Ā_n` over `low K`. -/
lemma sum_arrivalsBar (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (ℓ : ℝ → ℕ) (t : ℝ) (K : ℕ) (w : Profile P.r → ℝ) :
    ∑ ν ∈ lowProfiles P.r K, w ν * arrivalsBar prim n ω s ℓ t ν =
      ∑ ν ∈ lowProfiles P.r (K - 1),
          w (Function.update ν (firstPhase P) (ν (firstPhase P) + 1)) *
            arrivalsA prim n ω s ℓ t ν -
        ∑ ν ∈ lowProfiles P.r K, w ν * arrivalsA prim n ω s ℓ t ν := by
  unfold arrivalsBar
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [sum_arrival_reindex]

/-- Weighted sums of the departure term `D̄_n` over `low K`. -/
lemma sum_depBar (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (K : ℕ) (w : Profile P.r → ℝ) :
    ∑ ν ∈ lowProfiles P.r K, w ν * depBar prim n ω s t ν =
      ∑ m : Fin P.r, (∑ ν ∈ (lowProfiles P.r (K + 1)).filter (fun ν => 0 < ν m),
          w (Function.update ν m (ν m - 1)) * depD prim n ω s t ν m -
        ∑ ν ∈ lowProfiles P.r K, w ν * depD prim n ω s t ν m) := by
  unfold depBar
  simp_rw [Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_sub_distrib]
  rw [sum_departure_reindex m K w (fun ν => depD prim n ω s t ν m)]

/-- Weighted sums of the transition term `P̄_n` over `low K`. -/
lemma sum_transBar (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω)
    (s : ℝ → Profile P.r → ℝ) (t : ℝ) (K : ℕ) (w : Profile P.r → ℝ) :
    ∑ ν ∈ lowProfiles P.r K, w ν * transBar prim n ω s t ν =
      ∑ m : Fin P.r, if hm : m.val + 1 < P.r then
        (∑ ν ∈ (lowProfiles P.r K).filter (fun ν => 0 < ν m),
          w (Function.update (Function.update ν ⟨m.val + 1, hm⟩ (ν ⟨m.val + 1, hm⟩ + 1)) m
            (ν m - 1)) * transP prim n ω s t ν m -
          ∑ ν ∈ lowProfiles P.r K, w ν * transP prim n ω s t ν m) else 0 := by
  unfold transBar
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.val + 1 < P.r
  · simp only [dif_pos hm, mul_sub, Finset.sum_sub_distrib]
    have hne : m ≠ ⟨m.val + 1, hm⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [sum_transition_reindex m ⟨m.val + 1, hm⟩ hne K w (fun ν => transP prim n ω s t ν m)]
  · simp [dif_neg hm]

/-- Column balance: `q(t, j+1) ≤ q(0, j+1) + (arrivals to level `j` pools)`. -/
lemma qOf_le_column_balance {prim : Primitives P Ω μP} {n : ℕ} {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ) {t : ℝ} (ht : 0 ≤ t)
    (j : ℕ) :
    qOf (s t) (j + 1) ≤ qOf (prim.s0 n ω) (j + 1) +
      (∑ ν ∈ lowProfiles P.r (j + 1), arrivalsA prim n ω s ℓ t ν -
        ∑ ν ∈ lowProfiles P.r j, arrivalsA prim n ω s ℓ t ν) := by
  have heq : ∑ ν ∈ lowProfiles P.r (j + 1), s t ν =
      ∑ ν ∈ lowProfiles P.r (j + 1), prim.s0 n ω ν +
      ∑ ν ∈ lowProfiles P.r (j + 1), (1 : ℝ) * arrivalsBar prim n ω s ℓ t ν +
      ∑ ν ∈ lowProfiles P.r (j + 1), (1 : ℝ) * transBar prim n ω s t ν +
      ∑ ν ∈ lowProfiles P.r (j + 1), (1 : ℝ) * depBar prim n ω s t ν := by
    simp only [one_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ν _
    exact h.2.2.2.2.1 t ht ν
  rw [sum_arrivalsBar, sum_transBar, sum_depBar] at heq
  simp only [one_mul, Nat.add_sub_cancel] at heq
  have htr : ∀ m : Fin P.r, (if hm : m.val + 1 < P.r then
        (∑ ν ∈ (lowProfiles P.r (j + 1)).filter (fun ν => 0 < ν m), transP prim n ω s t ν m -
          ∑ ν ∈ lowProfiles P.r (j + 1), transP prim n ω s t ν m) else 0) = 0 := by
    intro m
    split_ifs
    · rw [Finset.sum_filter_of_ne (fun ν _ hne => ?_), sub_self]
      by_contra hpos
      push Not at hpos
      exact hne (transP_eq_zero_of_zero prim n ω s t ν m (by omega))
    · rfl
  simp only [htr, Finset.sum_const_zero, add_zero] at heq
  have hdep : ∀ m : Fin P.r, 0 ≤ ∑ ν ∈ (lowProfiles P.r (j + 1 + 1)).filter (fun ν => 0 < ν m),
      depD prim n ω s t ν m - ∑ ν ∈ lowProfiles P.r (j + 1), depD prim n ω s t ν m := by
    intro m
    rw [sub_nonneg]
    calc ∑ ν ∈ lowProfiles P.r (j + 1), depD prim n ω s t ν m
        = ∑ ν ∈ (lowProfiles P.r (j + 1)).filter (fun ν => 0 < ν m), depD prim n ω s t ν m := by
          rw [Finset.sum_filter_of_ne (fun ν _ hne => ?_)]
          by_contra hpos
          push Not at hpos
          exact hne (depD_eq_zero_of_zero prim n ω s t ν m (by omega))
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.filter_subset_filter _ (lowProfiles_mono (by omega))
          · intro ν _ _; exact depD_nonneg prim n ω s t ν m
  have hdep' := Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) => hdep m)
  unfold qOf
  linarith

end Construction

end UnknownLoads.Coxian

-- ===== B_L15 =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

lemma eq_zero_of_qOf_eq_zero {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {K : ℕ}
    (hq : qOf s K = 0) (ν : Profile r) (hν : K ≤ total ν) : s ν = 0 := by
  have hnot : ν ∉ lowProfiles r K := by rw [mem_lowProfiles]; omega
  have h1 := sum_le_hasSum (insert ν (lowProfiles r K)) (fun μ _ => (hs.1 μ).1) hs.2
  rw [Finset.sum_insert hnot] at h1
  unfold qOf at hq
  have := (hs.1 ν).1
  linarith

lemma uMass_le_of_qOf_eq_zero {r : ℕ} {s : Profile r → ℝ} (hs : InS s) {B : ℕ}
    (hq : qOf s (B + 1) = 0) : uMass s ≤ B := by
  have hK : ∀ ν, B < total ν → s ν = 0 := fun ν hν => eq_zero_of_qOf_eq_zero hs hq ν hν
  rw [uMass_eq_sum hs hK]
  calc ∑ i ∈ Finset.range B, qOf s (i + 1) ≤ ∑ i ∈ Finset.range B, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => qOf_le_one (fun ν => (hs.1 ν).1) _)
    _ = B := by simp

section Construction

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

/-- Pathwise mass bound: `u_n(t) ≤ B + 𝒩^λ_n(t)/n`. -/
lemma uMass_le_arrivals {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0S : InS (prim.s0 n ω)) {B : ℕ} (hB : qOf (prim.s0 n ω) (B + 1) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    uMass (s t) ≤ B + (arrivalCount prim n ω t : ℝ) / n := by
  obtain ⟨K, hK⟩ := h.2.1 t ht
  rw [uMass_eq_sum (h.1 t ht) hK]
  set S : ℕ → ℝ := fun k => ∑ ν ∈ lowProfiles P.r k, arrivalsA prim n ω s ℓ t ν
  have h1 : ∑ i ∈ Finset.range K, qOf (s t) (i + 1) ≤
      ∑ i ∈ Finset.range K, (qOf (prim.s0 n ω) (i + 1) + (S (i + 1) - S i)) :=
    Finset.sum_le_sum (fun i _ => qOf_le_column_balance h ht i)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub] at h1
  have hS0 : S 0 = 0 := by
    simp only [S]
    have : lowProfiles P.r 0 = ∅ := by ext ν; simp [mem_lowProfiles]
    simp [this]
  have hSK : S K ≤ (arrivalCount prim n ω t : ℝ) / n := sum_arrivalsA_le hn h ht _
  have hs0K : ∀ ν, B < total ν → prim.s0 n ω ν = 0 :=
    fun ν hν => eq_zero_of_qOf_eq_zero hs0S hB ν hν
  have hq0 := sum_qOf_le_uMass hs0S hs0K K
  have hu0 := uMass_le_of_qOf_eq_zero hs0S hB
  linarith

lemma leftLim_le_of_le {ℓ : ℝ → ℕ} (hℓ : IsCadlagOn (fun t => (ℓ t : ℝ))) {τ t : ℝ}
    (hτ : 0 < τ) (hτt : τ ≤ t) {L : ℕ} (hL : ∀ x ∈ Set.Icc (0 : ℝ) t, ℓ x ≤ L) :
    Function.leftLim ℓ τ ≤ L := by
  obtain ⟨δ, hδ, hconst⟩ := nat_cadlag_leftLim hℓ hτ
  set x := max (τ - δ / 2) (τ / 2)
  have hx : x ∈ Set.Ioo (τ - δ) τ := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
    max_lt (by linarith) (by linarith)⟩
  rw [← hconst x hx]
  apply hL
  exact ⟨le_trans (by linarith) (le_max_right _ _), le_trans hx.2.le hτt⟩

/-- Pathwise column bound: no pools beyond column `L + Δ` if thresholds stay `≤ L`. -/
lemma qOf_eq_zero_of_threshold_le {prim : Primitives P Ω μP} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    {s : ℝ → Profile P.r → ℝ} {ℓ : ℝ → ℕ} (h : Solves prim n ω s ℓ)
    (hs0 : ∀ ν, ∃ k : ℕ, (n : ℝ) * prim.s0 n ω ν = k)
    (hs0S : InS (prim.s0 n ω)) {B : ℕ} (hB : qOf (prim.s0 n ω) (B + 1) = 0)
    {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : ∀ x ∈ Set.Icc (0 : ℝ) t, ℓ x ≤ L) (hBL : B ≤ L + P.Δ) :
    qOf (s t) (L + P.Δ + 1) = 0 := by
  have hbal := qOf_le_column_balance h ht (L + P.Δ)
  have hq0 : qOf (prim.s0 n ω) (L + P.Δ + 1) = 0 := by
    have := qOf_antitone (fun ν => (hs0S.1 ν).1) (show B + 1 ≤ L + P.Δ + 1 by omega)
    have := qOf_nonneg hs0S (L + P.Δ + 1)
    linarith
  have hA : ∑ ν ∈ lowProfiles P.r (L + P.Δ + 1), arrivalsA prim n ω s ℓ t ν =
      ∑ ν ∈ lowProfiles P.r (L + P.Δ), arrivalsA prim n ω s ℓ t ν := by
    rw [← Finset.sum_sdiff (lowProfiles_mono (r := P.r) (show L + P.Δ ≤ L + P.Δ + 1 by omega))]
    rw [Finset.sum_eq_zero, zero_add]
    intro ν hν
    rw [Finset.mem_sdiff, mem_lowProfiles, mem_lowProfiles] at hν
    apply arrivalsA_eq_zero_of_high hn h hs0 ht ν
    intro j hj1 hj2
    have hτ := arrivalTime_pos_le prim hn ω ht hj1 hj2
    have := leftLim_le_of_le h.2.2.2.1 hτ.1 hτ.2 hL
    omega
  rw [hA, sub_self, add_zero, hq0] at hbal
  exact le_antisymm hbal (qOf_nonneg (h.1 t ht) _)

end Construction

end UnknownLoads.Coxian

-- ===== C_Meas =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

/-- A function right-continuous at every point is measurable (dyadic approximation from the
right). -/
lemma measurable_of_rightContinuous {f : ℝ → ℝ} (hf : ∀ t, ContinuousWithinAt f (Set.Ici t) t) :
    Measurable f := by
  let g : ℕ → ℝ → ℝ := fun k t => f ((⌈t * 2 ^ k⌉ : ℤ) / 2 ^ k)
  have hg : ∀ k, Measurable (g k) := by
    intro k
    have h1 : Measurable (fun t : ℝ => ⌈t * 2 ^ k⌉) :=
      Int.measurable_ceil.comp (measurable_id.mul_const _)
    have h2 : Measurable (fun j : ℤ => f ((j : ℝ) / 2 ^ k)) := measurable_from_top
    exact h2.comp h1
  apply measurable_of_tendsto_metrizable hg
  rw [tendsto_pi_nhds]
  intro t
  have hpt : Tendsto (fun k : ℕ => ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k) atTop (𝓝[≥] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hb : ∀ k : ℕ, |((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k - t| ≤ 1 / 2 ^ k := by
        intro k
        have hpos : (0 : ℝ) < 2 ^ k := by positivity
        have h1 := Int.le_ceil (t * 2 ^ k)
        have h2 := Int.ceil_lt_add_one (t * 2 ^ k)
        have e1 : t ≤ ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k := by rw [le_div_iff₀ hpos]; exact h1
        have e2 : ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k ≤ t + 1 / 2 ^ k := by
          rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']; linarith
        rw [abs_le]; constructor <;> linarith
      have h0 : Tendsto (fun k : ℕ => 1 / (2 : ℝ) ^ k) atTop (𝓝 0) := by
        have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        convert this using 1
        funext k; simp [one_div, inv_pow]
      have := squeeze_zero (fun k => abs_nonneg _) hb h0
      exact (tendsto_iff_dist_tendsto_zero).mpr (by simpa [Real.dist_eq] using this)
    · filter_upwards with k
      show t ≤ ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k
      rw [le_div_iff₀ (by positivity)]
      exact Int.le_ceil _
  exact (hf t).tendsto.comp hpt

/-- A càdlàg path on `[0, ∞)`, extended constantly to the left of `0`, is measurable. -/
lemma measurable_cadlag_ext {f : ℝ → ℝ} (hf : IsCadlagOn f) :
    Measurable (fun t => f (max t 0)) := by
  apply measurable_of_rightContinuous
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · apply ContinuousAt.continuousWithinAt
    refine (continuousAt_const (y := f 0)).congr ?_
    filter_upwards [Iio_mem_nhds ht] with x hx
    simp [max_eq_right (Set.mem_Iio.mp hx).le]
  · have h1 : ContinuousWithinAt (fun x : ℝ => max x 0) (Set.Ici t) t :=
      (continuous_id.max continuous_const).continuousWithinAt
    have h2 : Set.MapsTo (fun x : ℝ => max x 0) (Set.Ici t) (Set.Ici t) := by
      intro x hx
      simp only [Set.mem_Ici] at hx ⊢
      exact le_trans hx (le_max_left _ _)
    have h3 := ContinuousWithinAt.comp (g := f) (by
      rw [show max t 0 = t from max_eq_left ht]; exact (hf t ht).1) h1 h2
    exact h3

/-- A bounded càdlàg path is interval integrable on `[0, t]`. -/
lemma intervalIntegrable_cadlag {f : ℝ → ℝ} (hf : IsCadlagOn f) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → |f t| ≤ M) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  have hmeas := measurable_cadlag_ext hf
  have heq : Set.EqOn f (fun t => f (max t 0)) (Set.uIcc a b) := by
    intro t ht
    have : 0 ≤ t := le_trans (le_min ha hb) ht.1
    simp [max_eq_left this]
  rw [intervalIntegrable_iff']
  refine ⟨?_, HasFiniteIntegral.restrict_of_bounded (C := M) ?_ ?_⟩
  · exact ((hmeas.aestronglyMeasurable (μ := volume.restrict (Set.uIcc a b))).congr
      ((ae_restrict_mem measurableSet_uIcc).mono (fun t ht => (heq ht).symm)))
  · simp [Real.volume_Icc]
  · filter_upwards [ae_restrict_mem measurableSet_uIcc] with t ht
    have : 0 ≤ t := le_trans (le_min ha hb) ht.1
    simpa [Real.norm_eq_abs] using hM t this

end UnknownLoads.Coxian

-- ===== E_Lip =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

/-- Eventually `(L, ε)`-Lipschitz on `[0, T]` for every `ε > 0`. -/
def EvLip (G : ℕ → ℝ → ℝ) (T L : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
    |G n t - G n t'| ≤ L * |t - t'| + ε

lemma EvLip.add {G H : ℕ → ℝ → ℝ} {T L L' : ℝ} (hG : EvLip G T L) (hH : EvLip H T L') :
    EvLip (fun n t => G n t + H n t) T (L + L') := by
  intro ε hε
  filter_upwards [hG (ε / 2) (by positivity), hH (ε / 2) (by positivity)] with n h1 h2 t ht t' ht'
  have a := h1 t ht t' ht'
  have b := h2 t ht t' ht'
  calc |G n t + H n t - (G n t' + H n t')| ≤ |G n t - G n t'| + |H n t - H n t'| := by
        rw [show G n t + H n t - (G n t' + H n t') = (G n t - G n t') + (H n t - H n t') by ring]
        exact abs_add_le _ _
    _ ≤ (L + L') * |t - t'| + ε := by linarith

lemma EvLip.neg {G : ℕ → ℝ → ℝ} {T L : ℝ} (hG : EvLip G T L) :
    EvLip (fun n t => -G n t) T L := by
  intro ε hε
  filter_upwards [hG ε hε] with n h t ht t' ht'
  rw [show -G n t - -G n t' = -(G n t - G n t') by ring, abs_neg]
  exact h t ht t' ht'

lemma EvLip.sub {G H : ℕ → ℝ → ℝ} {T L L' : ℝ} (hG : EvLip G T L) (hH : EvLip H T L') :
    EvLip (fun n t => G n t - H n t) T (L + L') := by
  have := hG.add hH.neg
  simpa [sub_eq_add_neg] using this

lemma EvLip.const (c : ℝ) {T : ℝ} : EvLip (fun _ _ => c) T 0 := by
  intro ε hε
  filter_upwards with n t _ t' _
  simp; linarith

lemma EvLip.mono {G : ℕ → ℝ → ℝ} {T L L' : ℝ} (hG : EvLip G T L) (hLL' : L ≤ L') :
    EvLip G T L' := by
  intro ε hε
  filter_upwards [hG ε hε] with n h t ht t' ht'
  have := h t ht t' ht'
  have : L * |t - t'| ≤ L' * |t - t'| := mul_le_mul_of_nonneg_right hLL' (abs_nonneg _)
  linarith

lemma EvLip.congr {G H : ℕ → ℝ → ℝ} {T L : ℝ} (hG : EvLip G T L)
    (h : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, G n t = H n t) : EvLip H T L := by
  intro ε hε
  filter_upwards [hG ε hε, h] with n h1 h2 t ht t' ht'
  rw [← h2 t ht, ← h2 t' ht']
  exact h1 t ht t' ht'

lemma EvLip.sum {ι : Type*} (F : Finset ι) {G : ι → ℕ → ℝ → ℝ} {T : ℝ} {L : ι → ℝ}
    (hG : ∀ i ∈ F, EvLip (G i) T (L i)) :
    EvLip (fun n t => ∑ i ∈ F, G i n t) T (∑ i ∈ F, L i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using EvLip.const 0 (T := T)
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hG a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hG i (Finset.mem_insert_of_mem hi)))

lemma EvLip.ite {p : Prop} [Decidable p] {G H : ℕ → ℝ → ℝ} {T L L' : ℝ} (hG : EvLip G T L)
    (hH : EvLip H T L') (hL : 0 ≤ L) (hL' : 0 ≤ L') :
    EvLip (fun n t => if p then G n t else H n t) T (L + L') := by
  by_cases h : p
  · simpa [h] using hG.mono (by linarith)
  · simpa [h] using hH.mono (by linarith)

lemma EvLip.dite {p : Prop} [Decidable p] {G : p → ℕ → ℝ → ℝ} {T L : ℝ}
    (hG : ∀ hp : p, EvLip (G hp) T L) (hL : 0 ≤ L) :
    EvLip (fun n t => if hp : p then G hp n t else 0) T L := by
  by_cases h : p
  · simpa [h] using hG h
  · simpa [h] using (EvLip.const 0 (T := T)).mono hL

/-- Composition with a uniformly near-identity map: if `g_n → id` uniformly on `[0, X]` and the
inner paths `a_n` are `c`-Lipschitz with values in `[0, X]`, then `g_n ∘ a_n` is eventually
`(c, ε)`-Lipschitz. -/
lemma evLip_comp_near_id {g : ℕ → ℝ → ℝ} {a : ℕ → ℝ → ℝ} {T X c : ℝ}
    (hg : TendstoUniformlyOn g (fun x => x) atTop (Set.Icc 0 X))
    (ha : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, a n t ∈ Set.Icc 0 X)
    (hlip : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      |a n t - a n t'| ≤ c * |t - t'|) :
    EvLip (fun n t => g n (a n t)) T c := by
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hg
  filter_upwards [hg (ε / 2) (by positivity), ha, hlip] with n h1 h2 h3 t ht t' ht'
  have e1 := h1 (a n t) (h2 t ht)
  have e2 := h1 (a n t') (h2 t' ht')
  rw [Real.dist_eq] at e1 e2
  have e3 := h3 t ht t' ht'
  rw [abs_lt] at e1 e2
  rw [abs_le] at e3 ⊢
  constructor <;> linarith [e3.1, e3.2, e1.1, e1.2, e2.1, e2.2]

/-- Integral of a `[0,1]`-valued càdlàg path times `c ≥ 0`: values in `[0, c t]` and
`c`-Lipschitz. -/
lemma integral_cadlag_bounds {f : ℝ → ℝ} (hf : IsCadlagOn f) (hf01 : ∀ t, 0 ≤ t → 0 ≤ f t ∧ f t ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    0 ≤ ∫ τ in (0 : ℝ)..t, c * f τ ∧ ∫ τ in (0 : ℝ)..t, c * f τ ≤ c * t ∧
      |(∫ τ in (0 : ℝ)..t, c * f τ) - ∫ τ in (0 : ℝ)..t', c * f τ| ≤ c * |t - t'| := by
  have hM : ∀ x, 0 ≤ x → |f x| ≤ 1 := fun x hx => by
    rw [abs_le]; constructor <;> linarith [(hf01 x hx).1, (hf01 x hx).2]
  have hint : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun τ => c * f τ) volume a b :=
    fun a b ha hb => (intervalIntegrable_cadlag hf hM a b ha hb).const_mul c
  refine ⟨?_, ?_, ?_⟩
  · apply intervalIntegral.integral_nonneg ht
    intro u hu
    exact mul_nonneg hc (hf01 u hu.1).1
  · have : ∫ τ in (0 : ℝ)..t, c * f τ ≤ ∫ τ in (0 : ℝ)..t, c := by
      apply intervalIntegral.integral_mono_on ht (hint 0 t le_rfl ht) (by simp)
      intro u hu
      have := (hf01 u hu.1).2
      nlinarith
    simpa [mul_comm] using this
  · have key := intervalIntegral.integral_interval_sub_left (hint 0 t le_rfl ht) (hint 0 t' le_rfl ht')
    have key' : (∫ τ in (0 : ℝ)..t, c * f τ) - ∫ τ in (0 : ℝ)..t', c * f τ =
        ∫ τ in t'..t, c * f τ := key
    rw [key']
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t') (b := t)
      (f := fun τ => c * f τ) (C := c) (by
        intro x hx
        have hx0 : 0 ≤ x := by
          rcases Set.mem_uIoc.mp hx with h | h
          · linarith [h.1]
          · linarith [h.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
        have := hM x hx0
        nlinarith [abs_nonneg (f x)])
    rwa [Real.norm_eq_abs] at this

/-- Shifting a sequence by one preserves relative compactness with Lipschitz limits. -/
lemma relCompactLipLimits_of_succ {X : Type*} {F : ℕ → ℝ → X → ℝ} {T : ℝ}
    (h : RelCompactLipLimits (fun n => F (n + 1)) T) : RelCompactLipLimits F T := by
  have key : ∀ φ : ℕ → ℕ, StrictMono φ →
      StrictMono (fun k => φ (k + 1) - 1) ∧ ∀ k, φ (k + 1) - 1 + 1 = φ (k + 1) := by
    intro φ hφ
    have hφ1 : ∀ k, 1 ≤ φ (k + 1) := fun k => Nat.le_trans (Nat.le_add_left 1 k) (hφ.id_le (k + 1))
    refine ⟨fun a b hab => ?_, fun k => by have := hφ1 k; omega⟩
    have h1 := hφ (show a + 1 < b + 1 by omega)
    have h2 := hφ1 a
    show φ (a + 1) - 1 < φ (b + 1) - 1
    omega
  constructor
  · intro φ hφ
    obtain ⟨hφ', e⟩ := key φ hφ
    obtain ⟨ψ, hψ, g, hg⟩ := h.1 _ hφ'
    refine ⟨fun k => ψ k + 1, fun a b hab => by simpa using hψ hab, g, ?_⟩
    intro x
    have := hg x
    simp only [e] at this
    exact this
  · intro φ hφ g hg x
    obtain ⟨hφ', e⟩ := key φ hφ
    apply h.2 _ hφ' g _ x
    intro y
    have h1 := hg y
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (h1 ε hε)] with k hk
    simp only [e]
    exact hk

end UnknownLoads.Coxian

-- ===== E_P14 =====

open MeasureTheory Filter Topology
set_option linter.unusedSimpArgs false

namespace UnknownLoads.Coxian

lemma EvLip.shift {G : ℕ → ℝ → ℝ} {T L : ℝ} (hG : EvLip G T L) :
    EvLip (fun n t => G (n + 1) t) T L := by
  intro ε hε
  exact (tendsto_add_atTop_nat 1).eventually (hG ε hε)

lemma EvLip.const' (c : ℕ → ℝ) {T : ℝ} : EvLip (fun n _ => c n) T 0 := by
  intro ε hε
  filter_upwards with n t _ t' _
  simp; linarith

lemma sum_Icc_sub_le {r : ℕ → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) {N1 N2 : ℕ}
    (h : N1 ≤ N2) :
    0 ≤ ∑ j ∈ Finset.Icc 1 N2, r j - ∑ j ∈ Finset.Icc 1 N1, r j ∧
      ∑ j ∈ Finset.Icc 1 N2, r j - ∑ j ∈ Finset.Icc 1 N1, r j ≤ (N2 : ℝ) - N1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : ∑ j ∈ Finset.Icc 1 (N1 + (d + 1)), r j =
        ∑ j ∈ Finset.Icc 1 (N1 + d), r j + r (N1 + d + 1) := by
      rw [show N1 + (d + 1) = N1 + d + 1 by ring]
      exact Finset.sum_Icc_succ_top (by omega) _
    rw [hs]
    have := ih (by omega)
    have h0 := hr0 (N1 + d + 1)
    have h1 := hr1 (N1 + d + 1)
    push_cast at this ⊢
    constructor <;> linarith [this.1, this.2]

section Sys

variable {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}

lemma arrivalsA_diff (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω) (s : ℝ → Profile P.r → ℝ)
    (ℓ : ℝ → ℕ) (ν : Profile P.r) {t t' : ℝ} (ht : 0 ≤ t') (htt' : t' ≤ t) :
    |arrivalsA prim n ω s ℓ t ν - arrivalsA prim n ω s ℓ t' ν| ≤
      |(arrivalCount prim n ω t : ℝ) / n - (arrivalCount prim n ω t' : ℝ) / n| := by
  have hmono : arrivalCount prim n ω t' ≤ arrivalCount prim n ω t := by
    unfold arrivalCount
    apply (prim.N (0, 0, 0)).mono ω
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg) ht
    · exact mul_le_mul_of_nonneg_left htt' (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg)
  set rr : ℕ → ℝ := fun j => routeInd P (prim.U j ω) (leftLimState s (arrivalTime prim n ω j))
    (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν)
  have key := sum_Icc_sub_le (r := rr) (fun j => routeInd_nonneg _ _ _ _)
    (fun j => routeInd_le_one _ _ _ _) hmono
  unfold arrivalsA
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : ((arrivalCount prim n ω t' : ℕ) : ℝ) ≤ (arrivalCount prim n ω t : ℕ) := by
    exact_mod_cast hmono
  rw [show ∀ S S' : ℝ, 1 / (n : ℝ) * S - 1 / (n : ℝ) * S' = (S - S') / n from
      fun S S' => by ring,
    show (arrivalCount prim n ω t : ℝ) / n - (arrivalCount prim n ω t' : ℝ) / n =
      ((arrivalCount prim n ω t : ℝ) - arrivalCount prim n ω t') / n by ring]
  rw [abs_of_nonneg (div_nonneg key.1 hnn), abs_of_nonneg (div_nonneg (by linarith) hnn)]
  exact div_le_div_of_nonneg_right key.2 hnn

lemma arrivalsA_le (prim : Primitives P Ω μP) (n : ℕ) (ω : Ω) (s : ℝ → Profile P.r → ℝ)
    (ℓ : ℝ → ℕ) (ν : Profile P.r) (t : ℝ) :
    arrivalsA prim n ω s ℓ t ν ≤ (arrivalCount prim n ω t : ℝ) / n := by
  have := sum_Icc_sub_le (r := fun j => routeInd P (prim.U j ω)
    (leftLimState s (arrivalTime prim n ω j))
    (Function.leftLim ℓ (arrivalTime prim n ω j)) (P.enum.symm ν))
    (fun j => routeInd_nonneg _ _ _ _) (fun j => routeInd_le_one _ _ _ _)
    (Nat.zero_le (arrivalCount prim n ω t))
  rw [Finset.Icc_eq_empty_of_lt (show 0 < 1 by norm_num), Finset.sum_empty, sub_zero,
    Nat.cast_zero, sub_zero] at this
  unfold arrivalsA
  rw [one_div_mul_eq_div]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  exact div_le_div_of_nonneg_right this.2 (Nat.cast_nonneg _)

/-- The arrival processes are eventually `(λ, ε)`-Lipschitz on `[0, T]`. -/
lemma evLip_arrivals (sys : System P Ω μP) (ω : Ω) {T : ℝ}
    (hb : TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => (arrivalCount sys.toPrimitives n ω t : ℝ) / n)
      (fun t => P.lam * t) atTop (Set.Icc 0 T)) (ν : Profile P.r) :
    EvLip (fun n t => sys.A n ω t ν) T P.lam := by
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hb
  filter_upwards [hb (ε / 2) (by positivity)] with n hn
  have key : ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, t' ≤ t →
      |sys.A n ω t ν - sys.A n ω t' ν| ≤ P.lam * |t - t'| + ε := by
    intro t ht t' ht' htt'
    have h1 := arrivalsA_diff sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω) ν ht'.1 htt'
    have e1 := hn t ht
    have e2 := hn t' ht'
    rw [Real.dist_eq, abs_lt] at e1 e2
    have : |(arrivalCount sys.toPrimitives n ω t : ℝ) / n -
        (arrivalCount sys.toPrimitives n ω t' : ℝ) / n| ≤ P.lam * |t - t'| + ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr htt'), abs_le]
      constructor <;> nlinarith [P.lam_nonneg]
    exact le_trans h1 this
  intro t ht t' ht'
  rcases le_total t' t with h | h
  · exact key t ht t' ht' h
  · rw [abs_sub_comm, abs_sub_comm t t']; exact key t' ht' t ht h

lemma evLip_count_comp {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω μP) (ω : Ω) {X T c : ℝ}
    (hN : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => (N.count ((n : ℝ) * x) ω : ℝ) / n)
      (fun x => x) atTop (Set.Icc 0 X))
    (a : ℕ → ℝ → ℝ)
    (ha : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, a n t ∈ Set.Icc 0 X)
    (hlip : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      |a n t - a n t'| ≤ c * |t - t'|) :
    EvLip (fun n t => (1 / (n : ℝ)) * (N.count ((n : ℝ) * a n t) ω : ℝ)) T c := by
  have := evLip_comp_near_id hN ha hlip
  refine this.congr (Eventually.of_forall fun n t _ => ?_)
  show (N.count ((n : ℝ) * a n t) ω : ℝ) / n = 1 / (n : ℝ) * (N.count ((n : ℝ) * a n t) ω : ℝ)
  rw [one_div_mul_eq_div]

lemma p_nonneg (P : Params) (m : Fin P.r) : 0 ≤ P.p m := by
  by_cases h : m.val + 1 = P.r
  · rw [P.p_last m h]
  · exact (P.p_mem m h).1.le

lemma p_le_one (P : Params) (m : Fin P.r) : P.p m ≤ 1 := by
  by_cases h : m.val + 1 = P.r
  · rw [P.p_last m h]; norm_num
  · exact (P.p_mem m h).2.le

/-- Integral inner clocks of `𝒫_n` and `𝒟_n` with rate factor `c ∈ [0, μ_m ν(m)]`. -/
lemma clock_bounds (sys : System P Ω μP) {ω : Ω}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (ν : Profile P.r) (m : Fin P.r) {T q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T,
      (∫ τ in (0 : ℝ)..t, q * P.μ m * (ν m : ℝ) * sys.s n ω τ ν) ∈
        Set.Icc 0 (P.μ m * (ν m : ℝ) * T)) ∧
    (∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T,
      |(∫ τ in (0 : ℝ)..t, q * P.μ m * (ν m : ℝ) * sys.s n ω τ ν) -
        ∫ τ in (0 : ℝ)..t', q * P.μ m * (ν m : ℝ) * sys.s n ω τ ν| ≤
        q * P.μ m * (ν m : ℝ) * |t - t'|) := by
  have hc : 0 ≤ q * P.μ m * (ν m : ℝ) :=
    mul_nonneg (mul_nonneg hq0 (P.μ_pos m).le) (Nat.cast_nonneg _)
  have hμν : 0 ≤ P.μ m * (ν m : ℝ) := mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg _)
  constructor
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have h := hsol n hn
    have hb := integral_cadlag_bounds (h.2.2.1 ν) (fun x hx => ((h.1 x hx).1 ν)) hc ht.1 ht.1
    refine ⟨hb.1, le_trans hb.2.1 ?_⟩
    calc q * P.μ m * (ν m : ℝ) * t = q * (P.μ m * (ν m : ℝ) * t) := by ring
      _ ≤ 1 * (P.μ m * (ν m : ℝ) * T) := by
          apply mul_le_mul hq1 (mul_le_mul_of_nonneg_left ht.2 hμν)
            (mul_nonneg hμν ht.1) zero_le_one
      _ = _ := by ring
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht t' ht'
    have h := hsol n hn
    exact (integral_cadlag_bounds (h.2.2.1 ν) (fun x hx => ((h.1 x hx).1 ν)) hc ht.1 ht'.1).2.2

lemma evLip_trans (sys : System P Ω μP) {ω : Ω} {T : ℝ}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T)))
    (ν : Profile P.r) (m : Fin P.r) :
    EvLip (fun n t => sys.Ptr n ω t ν m) T (P.p m * P.μ m * (ν m : ℝ)) := by
  obtain ⟨h1, h2⟩ := clock_bounds sys hsol ν m (T := T) (p_nonneg P m) (p_le_one P m)
  exact evLip_count_comp (sys.N (ν, m.succ, 0)) ω (hc ν m 0) _ h1 h2

lemma evLip_dep (sys : System P Ω μP) {ω : Ω} {T : ℝ}
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T)))
    (ν : Profile P.r) (m : Fin P.r) :
    EvLip (fun n t => sys.D n ω t ν m) T ((1 - P.p m) * P.μ m * (ν m : ℝ)) := by
  obtain ⟨h1, h2⟩ := clock_bounds sys hsol ν m (T := T) (sub_nonneg.mpr (p_le_one P m))
    (by linarith [p_nonneg P m])
  exact evLip_count_comp (sys.N (ν, m.succ, 1)) ω (hc ν m 1) _ h1 h2

/-- Bound for `(1/n) 𝒩(n a)` with `0 ≤ a ≤ X`, uniformly in `n`. -/
lemma count_comp_bdd {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω μP) (ω : Ω) {X : ℝ} (hX : 0 ≤ X)
    (hN : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => (N.count ((n : ℝ) * x) ω : ℝ) / n)
      (fun x => x) atTop (Set.Icc 0 X)) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ a ∈ Set.Icc 0 X, |(1 / (n : ℝ)) * (N.count ((n : ℝ) * a) ω : ℝ)| ≤ M := by
  have hconv := hN.tendsto_at (show X ∈ Set.Icc 0 X from ⟨hX, le_rfl⟩)
  obtain ⟨M, hM⟩ := hconv.bddAbove_range
  refine ⟨M, fun n a ha => ?_⟩
  rw [abs_of_nonneg (by positivity), one_div_mul_eq_div]
  have hmono : N.count ((n : ℝ) * a) ω ≤ N.count ((n : ℝ) * X) ω :=
    N.mono ω (mul_nonneg (Nat.cast_nonneg _) ha.1) (mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _))
  have : ((N.count ((n : ℝ) * a) ω : ℕ) : ℝ) ≤ (N.count ((n : ℝ) * X) ω : ℕ) := by
    exact_mod_cast hmono
  have h2 := hM ⟨n, rfl⟩
  calc (N.count ((n : ℝ) * a) ω : ℝ) / n ≤ (N.count ((n : ℝ) * X) ω : ℝ) / n :=
        div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
    _ ≤ M := h2

/-- Pathwise Proposition 14. -/
theorem prop14_pathwise (sys : System P Ω μP) {ω : Ω} {T : ℝ} (hT : 0 ≤ T)
    (hsol : ∀ n : ℕ, 1 ≤ n → Solves sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω))
    (hb : TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => (arrivalCount sys.toPrimitives n ω t : ℝ) / n)
      (fun t => P.lam * t) atTop (Set.Icc 0 T))
    (hc : ∀ (ν : Profile P.r) (i : Fin P.r) (j : Fin 2),
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) => ((sys.N (ν, i.succ, j)).count ((n : ℝ) * t) ω : ℝ) / n)
        (fun t => t) atTop (Set.Icc 0 (P.μ i * (ν i : ℝ) * T))) :
    Prop14Property sys T ω := by
  have hμν : ∀ (m : Fin P.r) (ν : Profile P.r), 0 ≤ P.μ m * (ν m : ℝ) * T := fun m ν =>
    mul_nonneg (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg _)) hT
  have hA : ∀ ν, EvLip (fun n t => sys.A n ω t ν) T P.lam := evLip_arrivals sys ω hb
  have hPt : ∀ ν m, EvLip (fun n t => sys.Ptr n ω t ν m) T (P.p m * P.μ m * (ν m : ℝ)) :=
    evLip_trans sys hsol hc
  have hD : ∀ ν m, EvLip (fun n t => sys.D n ω t ν m) T ((1 - P.p m) * P.μ m * (ν m : ℝ)) :=
    evLip_dep sys hsol hc
  have hLP : ∀ (ν : Profile P.r) m, 0 ≤ P.p m * P.μ m * (ν m : ℝ) := fun ν m =>
    mul_nonneg (mul_nonneg (p_nonneg P m) (P.μ_pos m).le) (Nat.cast_nonneg _)
  have hLD : ∀ (ν : Profile P.r) m, 0 ≤ (1 - P.p m) * P.μ m * (ν m : ℝ) := fun ν m =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (p_le_one P m)) (P.μ_pos m).le) (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply relCompactLipLimits_of_asymp_lipschitz
    · intro ν
      obtain ⟨M, hM⟩ := (hb.tendsto_at (show T ∈ Set.Icc 0 T from ⟨hT, le_rfl⟩)).bddAbove_range
      refine ⟨M, fun n t ht => ?_⟩
      have h0 := arrivalsA_nonneg sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω) t ν
      have h1 := arrivalsA_le sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω) ν t
      have h2 : (arrivalCount sys.toPrimitives n ω t : ℝ) / n ≤
          (arrivalCount sys.toPrimitives n ω T : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have : arrivalCount sys.toPrimitives n ω t ≤ arrivalCount sys.toPrimitives n ω T := by
          unfold arrivalCount
          apply (sys.N (0, 0, 0)).mono ω
          · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg) ht.1
          · exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (Nat.cast_nonneg _) P.lam_nonneg)
        exact_mod_cast this
      have h3 := hM ⟨n, rfl⟩
      show |arrivalsA sys.toPrimitives n ω (sys.s n ω) (sys.ℓ n ω) t ν| ≤ M
      rw [abs_of_nonneg h0]
      exact le_trans h1 (le_trans h2 h3)
    · intro ν
      exact ⟨P.lam, P.lam_nonneg, hA ν⟩
  · intro m
    apply relCompactLipLimits_of_asymp_lipschitz
    · intro ν
      obtain ⟨M, hM⟩ := count_comp_bdd (sys.N (ν, m.succ, 0)) ω (hμν m ν) (hc ν m 0)
      refine ⟨M, fun n t ht => ?_⟩
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have := hM 0 0 ⟨le_rfl, hμν m ν⟩
        simp only [CharP.cast_eq_zero, div_zero, zero_mul, abs_zero] at this ⊢
        show |transP sys.toPrimitives 0 ω (sys.s 0 ω) t ν m| ≤ M
        simp [transP]; simpa using this
      obtain ⟨h1, -⟩ := clock_bounds sys hsol ν m (T := T) (p_nonneg P m) (p_le_one P m)
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp h1
      have h := hsol n hn
      have hb' := integral_cadlag_bounds (h.2.2.1 ν) (fun x hx => ((h.1 x hx).1 ν))
        (hLP ν m) ht.1 ht.1
      apply hM n
      refine ⟨hb'.1, le_trans hb'.2.1 ?_⟩
      have := mul_le_mul (p_le_one P m) (mul_le_mul_of_nonneg_left ht.2
        (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg (ν m))))
        (mul_nonneg (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg (ν m))) ht.1) zero_le_one
      nlinarith
    · intro ν
      exact ⟨_, hLP ν m, hPt ν m⟩
  · intro m
    apply relCompactLipLimits_of_asymp_lipschitz
    · intro ν
      obtain ⟨M, hM⟩ := count_comp_bdd (sys.N (ν, m.succ, 1)) ω (hμν m ν) (hc ν m 1)
      refine ⟨M, fun n t ht => ?_⟩
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have := hM 0 0 ⟨le_rfl, hμν m ν⟩
        show |depD sys.toPrimitives 0 ω (sys.s 0 ω) t ν m| ≤ M
        simp [depD]; simpa using this
      have h := hsol n hn
      have hb' := integral_cadlag_bounds (h.2.2.1 ν) (fun x hx => ((h.1 x hx).1 ν))
        (hLD ν m) ht.1 ht.1
      apply hM n
      refine ⟨hb'.1, le_trans hb'.2.1 ?_⟩
      have hp := p_nonneg P m
      have := mul_le_mul (show 1 - P.p m ≤ 1 by linarith) (mul_le_mul_of_nonneg_left ht.2
        (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg (ν m))))
        (mul_nonneg (mul_nonneg (P.μ_pos m).le (Nat.cast_nonneg (ν m))) ht.1) zero_le_one
      nlinarith
    · intro ν
      exact ⟨_, hLD ν m, hD ν m⟩
  · apply relCompactLipLimits_of_succ
    apply relCompactLipLimits_of_asymp_lipschitz
    · intro ν
      refine ⟨1, fun n t ht => ?_⟩
      have h := ((hsol (n + 1) (by omega)).1 t ht.1).1 ν
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    · intro ν
      -- s_n(ν) = s_n(0, ν) + Ā + P̄ + D̄
      have hAbar : EvLip (fun n t => arrivalsBar sys.toPrimitives n ω (sys.s n ω)
          (sys.ℓ n ω) t ν) T (P.lam + 0 + P.lam) := by
        unfold arrivalsBar
        exact (EvLip.ite (hA _) (EvLip.const 0) P.lam_nonneg le_rfl).sub (hA ν)
      have hPbar : EvLip (fun n t => transBar sys.toPrimitives n ω (sys.s n ω) t ν) T
          (∑ m : Fin P.r, (P.p m * P.μ m * ((ν m : ℝ) + 1) + 0 + P.p m * P.μ m * (ν m : ℝ))) := by
        unfold transBar
        apply EvLip.sum Finset.univ
        intro m _
        have hL0 : 0 ≤ P.p m * P.μ m * ((ν m : ℝ) + 1) + 0 + P.p m * P.μ m * (ν m : ℝ) := by
          have := hLP ν m
          have : 0 ≤ P.p m * P.μ m * ((ν m : ℝ) + 1) :=
            mul_nonneg (mul_nonneg (p_nonneg P m) (P.μ_pos m).le) (by positivity)
          linarith
        apply EvLip.dite _ hL0
        intro hm
        have hne : m ≠ ⟨m.val + 1, hm⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        set ν'' := Function.update (Function.update ν m (ν m + 1)) ⟨m.val + 1, hm⟩
          (ν ⟨m.val + 1, hm⟩ - 1)
        have hν'' : ν'' m = ν m + 1 := by
          simp only [ν'']
          rw [Function.update_of_ne hne, Function.update_self]
        have h1 := (EvLip.ite (p := 0 < ν ⟨m.val + 1, hm⟩) (hPt ν'' m) (EvLip.const 0) (hLP _ m)
          le_rfl).sub (hPt ν m)
        rw [hν''] at h1
        push_cast at h1
        exact h1
      have hDbar : EvLip (fun n t => depBar sys.toPrimitives n ω (sys.s n ω) t ν) T
          (∑ m : Fin P.r, ((1 - P.p m) * P.μ m * ((Function.update ν m (ν m + 1) m : ℕ) : ℝ) +
            (1 - P.p m) * P.μ m * (ν m : ℝ))) := by
        unfold depBar
        apply EvLip.sum Finset.univ
        intro m _
        exact (hD _ m).sub (hD ν m)
      have hsum := (((EvLip.const' (fun n => sys.s0 n ω ν) (T := T)).add hAbar).add hPbar).add
        hDbar
      have hs := hsum.congr (by
        filter_upwards [eventually_ge_atTop 1] with n hn t ht
        exact ((hsol n hn).2.2.2.2.1 t ht.1 ν).symm)
      exact ⟨_, le_max_right _ 0, (hs.mono (le_max_left _ 0)).shift⟩

end Sys

end UnknownLoads.Coxian

namespace UnknownLoads.Coxian

theorem prop14_main {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (sys : System P Ω μP) (T : ℝ) (hT : 0 < T) :
    ∀ᵐ ω ∂μP, Prop14Property sys T ω := by
  have harr := poisson_fslln (sys.N (0, 0, 0))
  have hall : ∀ᵐ ω ∂μP, ∀ x : Profile P.r × Fin P.r × Fin 2, ∀ T' : ℝ,
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) =>
        ((sys.N (x.1, x.2.1.succ, x.2.2)).count ((n : ℝ) * t) ω : ℝ) / n) (fun t => t) atTop
        (Set.Icc 0 T') := by
    rw [ae_all_iff]
    intro x
    exact poisson_fslln (sys.N (x.1, x.2.1.succ, x.2.2))
  filter_upwards [sys.solves, harr, hall] with ω h0 harrω hallω
  apply prop14_pathwise sys hT.le h0
  · have h := harrω (P.lam * T)
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with n hn t ht
    have ht' : P.lam * t ∈ Set.Icc 0 (P.lam * T) :=
      ⟨mul_nonneg P.lam_nonneg ht.1, mul_le_mul_of_nonneg_left ht.2 P.lam_nonneg⟩
    have := hn (P.lam * t) ht'
    simpa [arrivalCount, mul_assoc] using this
  · intro ν i j
    exact hallω (ν, i, j) _

end UnknownLoads.Coxian

open MeasureTheory Filter Topology
open UnknownLoads.Coxian

theorem solution {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (sys : System P Ω μP) (T : ℝ) (hT : 0 < T) :
    ∀ᵐ ω ∂μP, Prop14Property sys T ω :=
  prop14_main sys T hT
