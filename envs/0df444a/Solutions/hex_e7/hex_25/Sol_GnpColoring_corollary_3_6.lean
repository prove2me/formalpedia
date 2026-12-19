-- Prove2me | solution 1 for GnpColoring.corollary_3_6
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-19T05:43:17.940006+00:00
-- url     : https://prove2.me/submissions/6e763468-8dfb-4d20-8bcf-dd1146bf8895

import Mathlib
import Definitions.hex_31.hex_bb.Def_GnpColoring_accelSingle
import Definitions.hex_73.hex_6e.Def_GnpColoring_recolorGrad
import Definitions.hex_73.hex_67.Def_GnpColoring_IsValidPartition
import Definitions.hex_c2.hex_02.Def_GnpColoring_expect
import Definitions.hex_65.hex_cb.Def_GnpColoring_alphaW
import Definitions.hex_1a.hex_05.Def_GnpColoring_deltaBar
import Definitions.hex_61.hex_6a.Def_mm_spectral

open scoped Classical
open Finset

namespace GnpColoring

private lemma properColoringDist_nonneg {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 ≤ MarkovMixing.properColoringDist G q x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs
  · positivity
  · rfl

private lemma properColoringDist_pos_iff {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 < MarkovMixing.properColoringDist G q x ↔ MarkovMixing.IsProperColoring G x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      have hcard : 0 < Fintype.card {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} :=
        Fintype.card_pos_iff.mpr ⟨⟨x, h⟩⟩
      positivity
  · constructor
    · intro hlt; linarith
    · intro hx; exact False.elim (h hx)

private lemma properColoringDist_eq_of_proper {n q : ℕ} (G : SimpleGraph (Fin n))
    {x y : Fin n → Fin q} (hx : MarkovMixing.IsProperColoring G x) (hy : MarkovMixing.IsProperColoring G y) :
    MarkovMixing.properColoringDist G q x = MarkovMixing.properColoringDist G q y := by
  simp [MarkovMixing.properColoringDist, hx, hy]

private lemma deg_le_deltaBar_of_gb36 {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C : ℝ} (hd : 0 < d) (hA : 0 < A) (hα : 1 < alphaW C d)
    {v : Fin n} (hv : v ∈ globalBreakpoints G d η A C) :
    (G.degree v : ℝ) ≤ deltaBar d η := by
  rw [globalBreakpoints, mem_filter] at hv
  have h0 := hv.2 0 v SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp)
  simp only [SimpleGraph.Walk.support_nil, List.map_singleton, List.prod_singleton] at h0
  by_contra hgt
  push Not at hgt
  have hvw : vertexWeight G d η A C v = alphaW C d ^ A * (G.degree v : ℝ) / d := by
    simp [vertexWeight, not_le.mpr hgt]
  have hd_lt : d < (G.degree v : ℝ) := by
    have hpow : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd _
    have : deltaBar d η = d + d ^ ((1 : ℝ) / 2 + η) := rfl
    linarith
  have h1 : 1 < alphaW C d ^ A := Real.one_lt_rpow hα hA
  have h2 : 1 < (G.degree v : ℝ) / d := (one_lt_div hd).mpr hd_lt
  have h3 : 1 < alphaW C d ^ A * ((G.degree v : ℝ) / d) := one_lt_mul_of_lt_of_le h1 h2.le
  rw [mul_div_assoc] at hvw
  linarith

private lemma availCount_ge_q_sub_deg {n q : ℕ} (G : SimpleGraph (Fin n))
    (σ : Fin n → Fin q) (s : Fin n) :
    (q : ℝ) - (G.degree s : ℝ) ≤ (availCount G σ s : ℝ) := by
  have hcompl : (univ : Finset (Fin q)) \ (G.neighborFinset s).image σ ⊆
      univ.filter (fun c : Fin q => ∀ u, G.Adj s u → σ u ≠ c) := by
    intro c hc
    rw [mem_sdiff, mem_image] at hc
    rw [mem_filter]
    refine ⟨hc.1, fun u hu heq => hc.2 ⟨u, (G.mem_neighborFinset s u).mpr hu, heq⟩⟩
  have hle := card_le_card hcompl
  have hsdiff : q - ((G.neighborFinset s).image σ).card ≤
      ((univ : Finset (Fin q)) \ (G.neighborFinset s).image σ).card := by
    have h1 := card_sdiff_add_card_inter (univ : Finset (Fin q)) ((G.neighborFinset s).image σ)
    rw [univ_inter, card_fin] at h1
    omega
  have him : ((G.neighborFinset s).image σ).card ≤ G.degree s := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using
      (card_image_le (f := σ) (s := G.neighborFinset s))
  have hnat : q ≤ availCount G σ s + G.degree s := by
    have hle' : ((univ : Finset (Fin q)) \ (G.neighborFinset s).image σ).card ≤ availCount G σ s := by
      dsimp [availCount]
      convert hle using 2
    omega
  have hcast : (q : ℝ) ≤ (availCount G σ s : ℝ) + (G.degree s : ℝ) := by exact_mod_cast hnat
  linarith

private lemma availCount_fiber_eq36 {n q : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n)
    {x y : Fin n → Fin q} (hxy : ∀ w ∈ univ.erase s, y w = x w) :
    availCount G y s = availCount G x s := by
  simp only [availCount]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hc u hu
    rw [← hxy u (mem_erase.mpr ⟨(G.ne_of_adj hu).symm, mem_univ u⟩)]
    exact hc u hu
  · intro hc u hu
    rw [hxy u (mem_erase.mpr ⟨(G.ne_of_adj hu).symm, mem_univ u⟩)]
    exact hc u hu

private lemma innerPi_condExp_eq_double_sum_36 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ g) =
      ∑ x : V → Fin q, ∑ y : V → Fin q,
        if ∀ w ∈ Λ, y w = x w then
          f x * g y * μ x * μ y /
            ∑ z ∈ univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w), μ z
        else 0 := by
  simp only [MarkovMixing.innerPi]
  refine sum_congr rfl fun x _ => ?_
  set F := univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w)
  set Z := ∑ z ∈ F, μ z
  by_cases hZ : Z = 0
  · have hμx : μ x = 0 := by
      have hxF : x ∈ F := by simp [F]
      linarith [single_le_sum (fun z _ => hμ z) hxF, hμ x]
    simp [hμx, Z]
  · have hsplit : (∑ y : V → Fin q, if ∀ w ∈ Λ, y w = x w then
        f x * g y * μ x * μ y / Z else 0) =
        ∑ y ∈ F, f x * g y * μ x * μ y / Z := by
      rw [← sum_filter]
    rw [hsplit]
    have hpull : (∑ y ∈ F, f x * g y * μ x * μ y / Z) =
        (f x * μ x) * ((∑ y ∈ F, μ y * g y) / Z) := by
      have : ∀ y ∈ F, f x * g y * μ x * μ y / Z = (f x * μ x / Z) * (μ y * g y) := by
        intro y _; ring
      rw [sum_congr rfl this, ← mul_sum]; ring
    rw [hpull]
    simp only [SpinGirth5.condExp, F, Z]
    ring

private lemma innerPi_condExp_symm_36 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ g) =
      MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) g := by
  have hswap : MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) g =
      MarkovMixing.innerPi μ g (SpinGirth5.condExp μ Λ f) := by
    simp only [MarkovMixing.innerPi]
    refine sum_congr rfl fun x _ => by ring
  rw [hswap, innerPi_condExp_eq_double_sum_36 μ hμ Λ f g, innerPi_condExp_eq_double_sum_36 μ hμ Λ g f, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hxy : ∀ w ∈ Λ, y w = x w
  · have hyx : ∀ w ∈ Λ, x w = y w := fun w hw => (hxy w hw).symm
    have hfilt : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) =
        univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = x w := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hz w hw => (hz w hw).trans (hxy w hw), fun hz w hw => (hz w hw).trans (hyx w hw)⟩
    rw [if_pos hxy, if_pos hyx, hfilt]
    ring
  · have hyx : ¬ ∀ w ∈ Λ, x w = y w := fun h => hxy fun w hw => (h w hw).symm
    rw [if_neg hxy, if_neg hyx]

private lemma condExp_mul_fiber_const_36 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (Λ : Finset V) (h f : (V → Fin q) → ℝ)
    (hh : ∀ x y, (∀ w ∈ Λ, y w = x w) → h y = h x) (x : V → Fin q) :
    SpinGirth5.condExp μ Λ (fun y => h y * f y) x = h x * SpinGirth5.condExp μ Λ f x := by
  simp only [SpinGirth5.condExp]
  have hnum : (∑ y ∈ univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w), μ y * (h y * f y)) =
      h x * ∑ y ∈ univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w), μ y * f y := by
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [mem_filter] at hy
    rw [hh x y hy.2]; ring
  rw [hnum, mul_div_assoc]

private lemma condExp_condExp_self_36 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f : (V → Fin q) → ℝ)
    {x : V → Fin q} (hx : 0 < μ x) :
    SpinGirth5.condExp μ Λ (SpinGirth5.condExp μ Λ f) x = SpinGirth5.condExp μ Λ f x := by
  set F := univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w)
  set Z := ∑ y ∈ F, μ y
  have hZ : Z ≠ 0 := by
    have hxF : x ∈ F := by simp [F]
    linarith [single_le_sum (fun z _ => hμ z) hxF]
  have hfilt : ∀ y ∈ F, SpinGirth5.condExp μ Λ f y = SpinGirth5.condExp μ Λ f x := by
    intro y hy; rw [mem_filter] at hy
    have hfe : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) = F := by
      ext z; simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨fun hz w hw => (hz w hw).trans (hy.2 w hw), fun hz w hw => (hz w hw).trans (hy.2 w hw).symm⟩
    dsimp only [SpinGirth5.condExp]; rw [hfe]
  have hnum : (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) = Z * SpinGirth5.condExp μ Λ f x := by
    calc (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y)
        = ∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f x := sum_congr rfl fun y hy => by rw [hfilt y hy]
      _ = Z * SpinGirth5.condExp μ Λ f x := by rw [← sum_mul]
  dsimp only [SpinGirth5.condExp]
  show (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) / Z = (∑ y ∈ F, μ y * f y) / Z
  rw [hnum, mul_div_cancel_left₀ _ hZ]; rfl

private lemma innerPi_mul_sub_condExp_36 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V)
    (h f : (V → Fin q) → ℝ)
    (hh : ∀ x y, (∀ w ∈ Λ, y w = x w) → h y = h x) :
    MarkovMixing.innerPi μ f (fun x => h x * (f x - SpinGirth5.condExp μ Λ f x)) =
      ∑ x : V → Fin q, h x * (f x - SpinGirth5.condExp μ Λ f x) ^ 2 * μ x := by
  have h0 : MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x)
      (fun x => f x - SpinGirth5.condExp μ Λ f x) = 0 := by
    have hsplit : MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x)
        (fun x => f x - SpinGirth5.condExp μ Λ f x) =
        MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x) f -
          MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x)
            (SpinGirth5.condExp μ Λ f) := by
      simp only [MarkovMixing.innerPi, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => by ring
    rw [hsplit, innerPi_condExp_symm_36 μ hμ Λ]
    simp only [MarkovMixing.innerPi, sub_eq_zero]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < μ x
    · rw [condExp_mul_fiber_const_36 μ Λ h _ hh x, condExp_condExp_self_36 μ hμ Λ f hx]
    · have h0' : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ x)
      simp [h0']
  have hdiff : MarkovMixing.innerPi μ f (fun x => h x * (f x - SpinGirth5.condExp μ Λ f x)) -
      ∑ x : V → Fin q, h x * (f x - SpinGirth5.condExp μ Λ f x) ^ 2 * μ x =
      MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x)
        (fun x => f x - SpinGirth5.condExp μ Λ f x) := by
    simp only [MarkovMixing.innerPi, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => by ring
  linarith

private lemma isProper_update_iff {n q : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n)
    {x : Fin n → Fin q} (hx : MarkovMixing.IsProperColoring G x) (c : Fin q) :
    MarkovMixing.IsProperColoring G (Function.update x s c) ↔ ∀ u, G.Adj s u → x u ≠ c := by
  constructor
  · intro h u hu
    have hus : u ≠ s := (G.ne_of_adj hu).symm
    have h1 := h s u hu
    rw [Function.update_self, Function.update_of_ne hus] at h1
    exact h1.symm
  · intro hc a b hadj
    by_cases has : a = s
    · subst has
      have hba : b ≠ a := (G.ne_of_adj hadj).symm
      rw [Function.update_self, Function.update_of_ne hba]
      exact (hc b hadj).symm
    · by_cases hbs : b = s
      · subst hbs
        rw [Function.update_self, Function.update_of_ne has]
        exact hc a hadj.symm
      · rw [Function.update_of_ne has, Function.update_of_ne hbs]
        exact hx a b hadj

private lemma accelSingle_eq_neg_sum_recolorGrad {n q : ℕ} (G : SimpleGraph (Fin n))
    (f : (Fin n → Fin q) → ℝ) (s : Fin n) {x : Fin n → Fin q}
    (hx : MarkovMixing.IsProperColoring G x) :
    accelSingle G q s f x = - ∑ c : Fin q, recolorGrad G f c x s := by
  let μ := MarkovMixing.properColoringDist G q
  let A := univ.filter (fun c : Fin q => ∀ u, G.Adj s u → x u ≠ c)
  have hcard : (A.card : ℝ) = (availCount G x s : ℝ) := rfl
  have hxA : x s ∈ A := mem_filter.mpr ⟨mem_univ _, fun u hu => (hx s u hu).symm⟩
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x s, hxA⟩
  have hsum_fib : ∀ g : (Fin n → Fin q) → ℝ,
      (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ.erase s, z w = x w), μ z * g z) =
      μ x * ∑ c ∈ A, g (Function.update x s c) := by
    intro g
    have hbij : (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ.erase s, z w = x w), μ z * g z) =
        ∑ c : Fin q, μ (Function.update x s c) * g (Function.update x s c) := by
      refine sum_bij (fun z _ => z s) ?_ ?_ ?_ ?_
      · intro z _; exact mem_univ _
      · intro z₁ hz₁ z₂ hz₂ hzs
        rw [mem_filter] at hz₁ hz₂
        funext w
        by_cases hws : w = s
        · subst hws; exact hzs
        · rw [hz₁.2 w (mem_erase.mpr ⟨hws, mem_univ w⟩), hz₂.2 w (mem_erase.mpr ⟨hws, mem_univ w⟩)]
      · intro c _
        refine ⟨Function.update x s c, mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩, Function.update_self _ _ _⟩
        exact Function.update_of_ne (mem_erase.mp hw).1 _ _
      · intro z hz
        rw [mem_filter] at hz
        have hzeq : Function.update x s (z s) = z := by
          funext w
          by_cases hws : w = s
          · subst hws; simp
          · rw [Function.update_of_ne hws, hz.2 w (mem_erase.mpr ⟨hws, mem_univ w⟩)]
        rw [hzeq]
    rw [hbij]
    have hterm : ∀ c : Fin q, μ (Function.update x s c) * g (Function.update x s c) =
        if c ∈ A then μ x * g (Function.update x s c) else 0 := fun c => by
      by_cases hc : c ∈ A
      · rw [if_pos hc]
        have hc' : ∀ u, G.Adj s u → x u ≠ c := (mem_filter.mp hc).2
        have hup := (isProper_update_iff G s hx c).mpr hc'
        dsimp only [μ]
        rw [properColoringDist_eq_of_proper G hup hx]
      · rw [if_neg hc]
        have hc' : ¬ ∀ u, G.Adj s u → x u ≠ c := fun h => hc (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hup : ¬ MarkovMixing.IsProperColoring G (Function.update x s c) := by
          rwa [isProper_update_iff G s hx c]
        simp [μ, MarkovMixing.properColoringDist, hup]
    simp_rw [hterm, ← sum_filter, mul_sum]
    congr 1; ext w; simp [A]
  have hden : (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ.erase s, z w = x w), μ z) =
      μ x * (A.card : ℝ) := by
    have h1 := hsum_fib (fun _ => 1)
    simpa [mul_one, sum_const, nsmul_eq_mul, mul_comm] using h1
  have hμx_ne : μ x ≠ 0 := ((properColoringDist_pos_iff G x).mpr hx).ne'
  have hcond : SpinGirth5.condExp μ (univ.erase s) f x =
      (∑ c ∈ A, f (Function.update x s c)) / (A.card : ℝ) := by
    have hnum_eq : SpinGirth5.condExp μ (univ.erase s) f x =
        (μ x * ∑ c ∈ A, f (Function.update x s c)) / (μ x * (A.card : ℝ)) := by
      dsimp only [SpinGirth5.condExp]
      congr 1
      · convert hsum_fib f using 2
        exact Finset.filter_congr_decidable _ _ _
      · convert hden using 2
        exact Finset.filter_congr_decidable _ _ _
    rw [hnum_eq, mul_div_mul_left _ _ hμx_ne]
  have hacc : accelSingle G q s f x =
      (A.card : ℝ) * f x - ∑ c ∈ A, f (Function.update x s c) := by
    dsimp only [accelSingle, SpinGirth5.singleLap, SpinGirth5.heatBath]
    change (availCount G x s : ℝ) * (f x - SpinGirth5.condExp μ (univ.erase s) f x) = _
    rw [← hcard, hcond, mul_sub, mul_div_cancel₀ _ hcard_pos.ne']
  have hgrad : ∑ c : Fin q, recolorGrad G f c x s =
      ∑ c ∈ A, (f (Function.update x s c) - f x) := by
    simp only [recolorGrad, ← sum_filter]
    rfl
  rw [hacc, hgrad, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

private lemma accelSingle_sq_eq_half_recolorGrad {n q : ℕ} (G : SimpleGraph (Fin n))
    (f : (Fin n → Fin q) → ℝ) (s : Fin n) :
    MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (accelSingle G q s f) =
      (1 / 2 : ℝ) * ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
        (fun σ => recolorGrad G f c σ s ^ 2) := by
  set μ := MarkovMixing.properColoringDist G q
  have h1 : MarkovMixing.innerPi μ f (accelSingle G q s f) =
      - ∑ σ : Fin n → Fin q, ∑ c : Fin q, μ σ * f σ * recolorGrad G f c σ s := by
    rw [MarkovMixing.innerPi, ← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    by_cases hσ : MarkovMixing.IsProperColoring G σ
    · rw [accelSingle_eq_neg_sum_recolorGrad G f s hσ]
      simp only [mul_neg, mul_sum, neg_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun c _ => by ring
    · simp only [μ, MarkovMixing.properColoringDist, if_neg hσ, mul_zero, zero_mul, sum_const_zero, neg_zero]
  have hinv : (∑ σ : Fin n → Fin q, ∑ c : Fin q, μ σ * f σ * recolorGrad G f c σ s) =
      ∑ σ : Fin n → Fin q, ∑ c : Fin q,
        μ (Function.update σ s c) * f (Function.update σ s c) *
          recolorGrad G f (σ s) (Function.update σ s c) s := by
    rw [← sum_product', ← sum_product']
    refine sum_bij (fun p _ => (Function.update p.1 s p.2, p.1 s)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro p₁ _ p₂ _ hp
      refine Prod.ext (funext fun w => ?_) ?_
      · by_cases hws : w = s
        · subst hws; exact congrArg Prod.snd hp
        · have h1 := congrFun (congrArg Prod.fst hp) w
          simpa [Function.update_of_ne hws] using h1
      · have h1 := congrFun (congrArg Prod.fst hp) s
        simpa using h1
    · intro q' _
      refine ⟨(Function.update q'.1 s q'.2, q'.1 s), mem_univ _, ?_⟩
      refine Prod.ext (funext fun w => ?_) ?_
      · by_cases hws : w = s
        · subst hws; simp
        · simp [Function.update_of_ne hws]
      · simp
    · intro p _
      dsimp only
      have hupd : Function.update (Function.update p.1 s p.2) s (p.1 s) = p.1 := by
        funext w; by_cases hws : w = s <;> simp [Function.update_of_ne, hws]
      have hupd_s : Function.update p.1 s p.2 s = p.2 := Function.update_self _ _ _
      rw [hupd, hupd_s]
  have hterm : ∀ σ : Fin n → Fin q, ∀ c : Fin q,
      -(μ σ * f σ * recolorGrad G f c σ s +
        μ (Function.update σ s c) * f (Function.update σ s c) *
          recolorGrad G f (σ s) (Function.update σ s c) s) =
      μ σ * recolorGrad G f c σ s ^ 2 := by
    intro σ c
    by_cases hσ : MarkovMixing.IsProperColoring G σ
    · by_cases hc : ∀ u, G.Adj s u → σ u ≠ c
      · have hup := (isProper_update_iff G s hσ c).mpr hc
        have hc' : ∀ u, G.Adj s u → Function.update σ s c u ≠ σ s := fun u hu => by
          rw [Function.update_of_ne (G.ne_of_adj hu).symm]
          exact (hσ s u hu).symm
        have hupd : Function.update (Function.update σ s c) s (σ s) = σ := by
          funext w; by_cases hws : w = s <;> simp [Function.update_of_ne, hws]
        simp only [recolorGrad, if_pos hc, if_pos hc', hupd]
        dsimp only [μ]
        rw [properColoringDist_eq_of_proper G hup hσ]
        ring
      · have hup : ¬ MarkovMixing.IsProperColoring G (Function.update σ s c) := by
          rwa [isProper_update_iff G s hσ c]
        have h0 : μ (Function.update σ s c) = 0 := by simp [μ, MarkovMixing.properColoringDist, hup]
        simp [recolorGrad, hc, h0]
    · have h0 : μ σ = 0 := by simp [μ, MarkovMixing.properColoringDist, hσ]
      have h0' : μ (Function.update σ s c) * f (Function.update σ s c) *
          recolorGrad G f (σ s) (Function.update σ s c) s = 0 := by
        by_cases hup : MarkovMixing.IsProperColoring G (Function.update σ s c)
        · have hnot : ¬ ∀ u, G.Adj s u → Function.update σ s c u ≠ σ s := by
            intro hc'
            apply hσ
            intro a b hadj
            by_cases has : a = s
            · subst has
              have hba := (G.ne_of_adj hadj).symm
              have h := hc' b hadj
              rw [Function.update_of_ne hba] at h
              exact h.symm
            · by_cases hbs : b = s
              · subst hbs
                have h := hc' a hadj.symm
                rw [Function.update_of_ne has] at h
                exact h
              · have h := hup a b hadj
                rw [Function.update_of_ne has, Function.update_of_ne hbs] at h
                exact h
          simp [recolorGrad, hnot]
        · have hμ0 : μ (Function.update σ s c) = 0 := by simp [μ, MarkovMixing.properColoringDist, hup]
          simp [hμ0]
      simp [h0, h0']
  have hsum_eq : 2 * MarkovMixing.innerPi μ f (accelSingle G q s f) =
      ∑ c : Fin q, expect μ (fun σ => recolorGrad G f c σ s ^ 2) := by
    have h1' : MarkovMixing.innerPi μ f (accelSingle G q s f) =
        - ∑ σ : Fin n → Fin q, ∑ c : Fin q,
          μ (Function.update σ s c) * f (Function.update σ s c) *
            recolorGrad G f (σ s) (Function.update σ s c) s := by
      rw [h1, hinv]
    calc 2 * MarkovMixing.innerPi μ f (accelSingle G q s f)
        = MarkovMixing.innerPi μ f (accelSingle G q s f) +
            MarkovMixing.innerPi μ f (accelSingle G q s f) := by ring
      _ = ∑ σ : Fin n → Fin q, ∑ c : Fin q,
            -(μ σ * f σ * recolorGrad G f c σ s +
              μ (Function.update σ s c) * f (Function.update σ s c) *
                recolorGrad G f (σ s) (Function.update σ s c) s) := by
          rw [congrArg₂ (· + ·) h1 h1', ← neg_add, ← sum_add_distrib, ← sum_neg_distrib]
          refine sum_congr rfl fun σ _ => ?_
          rw [← sum_add_distrib, ← sum_neg_distrib]
      _ = ∑ σ : Fin n → Fin q, ∑ c : Fin q, μ σ * recolorGrad G f c σ s ^ 2 :=
          sum_congr rfl fun σ _ => sum_congr rfl fun c _ => hterm σ c
      _ = ∑ c : Fin q, expect μ (fun σ => recolorGrad G f c σ s ^ 2) := by
          rw [sum_comm]; rfl
  linarith

private lemma adj_pair_offdiag_nonneg {n q : ℕ} (G : SimpleGraph (Fin n)) (f : (Fin n → Fin q) → ℝ)
    {s t : Fin n} (hadj : G.Adj s t) :
    ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
        (fun σ => recolorGrad G f c σ s * recolorGrad G f c σ t) ≤
      MarkovMixing.innerPi (MarkovMixing.properColoringDist G q)
        (accelSingle G q s f) (accelSingle G q t f) := by
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg (q := q) G
  have hst : s ≠ t := G.ne_of_adj hadj
  have hinner : MarkovMixing.innerPi μ (accelSingle G q s f) (accelSingle G q t f) =
      ∑ σ : Fin n → Fin q, ∑ c : Fin q, ∑ c' : Fin q,
        μ σ * recolorGrad G f c σ s * recolorGrad G f c' σ t := by
    rw [MarkovMixing.innerPi]
    refine sum_congr rfl fun σ _ => ?_
    by_cases hσ : MarkovMixing.IsProperColoring G σ
    · rw [accelSingle_eq_neg_sum_recolorGrad G f s hσ, accelSingle_eq_neg_sum_recolorGrad G f t hσ]
      rw [neg_mul, mul_neg, neg_neg, sum_mul]
      simp_rw [mul_sum, sum_mul]
      refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by ring
    · have h0 : μ σ = 0 := by simp [μ, MarkovMixing.properColoringDist, hσ]
      simp [h0]
  have hdiag : (∑ c : Fin q, expect μ (fun σ => recolorGrad G f c σ s * recolorGrad G f c σ t)) =
      ∑ σ : Fin n → Fin q, ∑ c : Fin q, μ σ * recolorGrad G f c σ s * recolorGrad G f c σ t := by
    simp only [expect]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun c _ => by ring
  let Good : (Fin n → Fin q) × Fin q × Fin q → Prop := fun p =>
    MarkovMixing.IsProperColoring G p.1 ∧
    (∀ u, G.Adj s u → p.1 u ≠ p.2.1) ∧
    (∀ u, G.Adj t u → p.1 u ≠ p.2.2) ∧
    p.2.1 ≠ p.2.2 ∧ p.2.1 ≠ p.1 s ∧ p.2.2 ≠ p.1 t
  let term : (Fin n → Fin q) × Fin q × Fin q → ℝ := fun p =>
    if Good p then μ p.1 * (f (Function.update p.1 s p.2.1) - f p.1) *
      (f (Function.update p.1 t p.2.2) - f p.1) else 0
  have hdiff_eq : MarkovMixing.innerPi μ (accelSingle G q s f) (accelSingle G q t f) -
      ∑ c : Fin q, expect μ (fun σ => recolorGrad G f c σ s * recolorGrad G f c σ t) =
      ∑ p : (Fin n → Fin q) × Fin q × Fin q, term p := by
    rw [hinner, hdiag, ← sum_sub_distrib]
    have hprod : (∑ p : (Fin n → Fin q) × Fin q × Fin q, term p) =
        ∑ σ : Fin n → Fin q, ∑ c : Fin q, ∑ c' : Fin q, term (σ, c, c') := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun σ _ => Fintype.sum_prod_type _
    rw [hprod]
    refine sum_congr rfl fun σ _ => ?_
    have hsub : (∑ c : Fin q, ∑ c' : Fin q, μ σ * recolorGrad G f c σ s * recolorGrad G f c' σ t) -
        ∑ c : Fin q, μ σ * recolorGrad G f c σ s * recolorGrad G f c σ t =
        ∑ c : Fin q, ∑ c' : Fin q, if c ≠ c' then
          μ σ * recolorGrad G f c σ s * recolorGrad G f c' σ t else 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      have hite : (∑ c' : Fin q, if c ≠ c' then μ σ * recolorGrad G f c σ s * recolorGrad G f c' σ t else 0) =
          (∑ c' : Fin q, μ σ * recolorGrad G f c σ s * recolorGrad G f c' σ t) -
            μ σ * recolorGrad G f c σ s * recolorGrad G f c σ t := by
        have : (∑ c' : Fin q, if c ≠ c' then μ σ * recolorGrad G f c σ s * recolorGrad G f c' σ t else 0) +
            μ σ * recolorGrad G f c σ s * recolorGrad G f c σ t =
            ∑ c' : Fin q, μ σ * recolorGrad G f c σ s * recolorGrad G f c' σ t := by
          have h1 : μ σ * recolorGrad G f c σ s * recolorGrad G f c σ t =
              ∑ c' : Fin q, if c = c' then μ σ * recolorGrad G f c σ s * recolorGrad G f c' σ t else 0 := by
            simp
          rw [h1, ← sum_add_distrib]
          refine sum_congr rfl fun c' _ => by by_cases hcc : c = c' <;> simp [hcc]
        linarith
      rw [hite]
    rw [hsub]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
    by_cases hσ : MarkovMixing.IsProperColoring G σ
    · by_cases hcs : ∀ u, G.Adj s u → σ u ≠ c
      · by_cases hct : ∀ u, G.Adj t u → σ u ≠ c'
        · by_cases hcc : c ≠ c'
          · by_cases hcs0 : c ≠ σ s
            · by_cases hct0 : c' ≠ σ t
              · have hgood : Good (σ, c, c') := ⟨hσ, hcs, hct, hcc, hcs0, hct0⟩
                simp only [term, if_pos hgood, if_pos hcc, recolorGrad, if_pos hcs, if_pos hct]
              · push Not at hct0
                simp [term, Good, recolorGrad, hct0]
            · push Not at hcs0
              simp [term, Good, recolorGrad, hcs0]
          · push Not at hcc
            simp [term, Good, hcc]
        · simp [term, Good, recolorGrad, hct]
      · simp [term, Good, recolorGrad, hcs]
    · have h0 : μ σ = 0 := by simp [μ, MarkovMixing.properColoringDist, hσ]
      simp [term, Good, hσ, h0]
  let T1 : (Fin n → Fin q) × Fin q × Fin q → (Fin n → Fin q) × Fin q × Fin q :=
    fun p => (Function.update p.1 s p.2.1, p.1 s, p.2.2)
  let T2 : (Fin n → Fin q) × Fin q × Fin q → (Fin n → Fin q) × Fin q × Fin q :=
    fun p => (Function.update p.1 t p.2.2, p.2.1, p.1 t)
  have hT1_inv : ∀ p, T1 (T1 p) = p := fun ⟨σ, c, c'⟩ => by
    dsimp only [T1]
    refine Prod.ext (funext fun w => ?_) (Prod.ext (by simp) rfl)
    by_cases hws : w = s <;> simp [Function.update_of_ne, hws]
  have hT2_inv : ∀ p, T2 (T2 p) = p := fun ⟨σ, c, c'⟩ => by
    dsimp only [T2]
    refine Prod.ext (funext fun w => ?_) (Prod.ext rfl (by simp))
    by_cases hwt : w = t <;> simp [Function.update_of_ne, hwt]
  have hT1_good : ∀ p, Good p → Good (T1 p) := by
    rintro ⟨σ, c, c'⟩ ⟨hσ, hcs, hct, hcc, hcs0, hct0⟩
    dsimp only [Good, T1] at *
    have hσ1 : MarkovMixing.IsProperColoring G (Function.update σ s c) :=
      (isProper_update_iff G s hσ c).mpr hcs
    refine ⟨hσ1, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [Function.update_of_ne (G.ne_of_adj hu).symm]
      exact (hσ s u hu).symm
    · intro u hu
      by_cases hus : u = s
      · subst hus; rw [Function.update_self]; exact hcc
      · rw [Function.update_of_ne hus]; exact hct u hu
    · exact fun h => hct s hadj.symm h
    · simp only [Function.update_self]; exact hcs0.symm
    · rw [Function.update_of_ne hst.symm]; exact hct0
  have hT2_good : ∀ p, Good p → Good (T2 p) := by
    rintro ⟨σ, c, c'⟩ ⟨hσ, hcs, hct, hcc, hcs0, hct0⟩
    dsimp only [Good, T2] at *
    have hσ2 : MarkovMixing.IsProperColoring G (Function.update σ t c') :=
      (isProper_update_iff G t hσ c').mpr hct
    refine ⟨hσ2, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases hut : u = t
      · subst hut; rw [Function.update_self]; exact hcc.symm
      · rw [Function.update_of_ne hut]; exact hcs u hu
    · intro u hu
      rw [Function.update_of_ne (G.ne_of_adj hu).symm]
      exact (hσ t u hu).symm
    · exact fun h => hcs t hadj h.symm
    · rw [Function.update_of_ne hst]; exact hcs0
    · simp only [Function.update_self]; exact hct0.symm
  have hT1_good_iff : ∀ p, Good (T1 p) ↔ Good p := fun p =>
    ⟨fun h => by simpa [hT1_inv p] using hT1_good (T1 p) h, hT1_good p⟩
  have hT2_good_iff : ∀ p, Good (T2 p) ↔ Good p := fun p =>
    ⟨fun h => by simpa [hT2_inv p] using hT2_good (T2 p) h, hT2_good p⟩
  have hsum_T1 : (∑ p, term p) = ∑ p, term (T1 p) := by
    refine sum_bij (fun p _ => T1 p) (fun _ _ => mem_univ _)
      (fun p₁ _ p₂ _ h => by have := congrArg T1 h; rwa [hT1_inv, hT1_inv] at this)
      (fun p _ => ⟨T1 p, mem_univ _, hT1_inv p⟩) (fun p _ => congrArg term (hT1_inv p).symm)
  have hsum_T2 : (∑ p, term p) = ∑ p, term (T2 p) := by
    refine sum_bij (fun p _ => T2 p) (fun _ _ => mem_univ _)
      (fun p₁ _ p₂ _ h => by have := congrArg T2 h; rwa [hT2_inv, hT2_inv] at this)
      (fun p _ => ⟨T2 p, mem_univ _, hT2_inv p⟩) (fun p _ => congrArg term (hT2_inv p).symm)
  have hsum_T12 : (∑ p, term p) = ∑ p, term (T1 (T2 p)) := by
    rw [hsum_T1]
    refine sum_bij (fun p _ => T2 p) (fun _ _ => mem_univ _)
      (fun p₁ _ p₂ _ h => by have := congrArg T2 h; rwa [hT2_inv, hT2_inv] at this)
      (fun p _ => ⟨T2 p, mem_univ _, hT2_inv p⟩)
      (fun p _ => congrArg (fun x => term (T1 x)) (hT2_inv p).symm)
  have h4_nonneg : 0 ≤ ∑ p : (Fin n → Fin q) × Fin q × Fin q,
      (term p + term (T1 p) + term (T2 p) + term (T1 (T2 p))) := by
    refine sum_nonneg fun ⟨σ, c, c'⟩ _ => ?_
    by_cases hp : Good (σ, c, c')
    · have hp1 : Good (T1 (σ, c, c')) := hT1_good _ hp
      have hp2 : Good (T2 (σ, c, c')) := hT2_good _ hp
      have hp12 : Good (T1 (T2 (σ, c, c'))) := hT1_good _ hp2
      have hupd1 : Function.update (Function.update σ s c) s (σ s) = σ := by
        funext w; by_cases hws : w = s <;> simp [Function.update_of_ne, hws]
      have hupd2 : Function.update (Function.update σ t c') t (σ t) = σ := by
        funext w; by_cases hwt : w = t <;> simp [Function.update_of_ne, hwt]
      have hcomm : Function.update (Function.update σ s c) t c' =
          Function.update (Function.update σ t c') s c := by
        funext w
        by_cases hwt : w = t
        · subst hwt; simp [Function.update_of_ne hst.symm]
        · by_cases hws : w = s
          · subst hws; simp [Function.update_of_ne hst]
          · simp [Function.update_of_ne hwt, Function.update_of_ne hws]
      have hμ1 : μ (T1 (σ, c, c')).1 = μ σ := properColoringDist_eq_of_proper G hp1.1 hp.1
      have hμ2 : μ (T2 (σ, c, c')).1 = μ σ := properColoringDist_eq_of_proper G hp2.1 hp.1
      have hμ12 : μ (T1 (T2 (σ, c, c'))).1 = μ σ := properColoringDist_eq_of_proper G hp12.1 hp.1
      have h12_s : Function.update (T1 (T2 (σ, c, c'))).1 s (T1 (T2 (σ, c, c'))).2.1 =
          Function.update σ t c' := by
        dsimp only [T1, T2]
        funext w
        by_cases hws : w = s
        · subst hws; simp [Function.update_of_ne hst]
        · by_cases hwt : w = t
          · subst hwt; simp [Function.update_of_ne hst.symm]
          · simp [Function.update_of_ne hws, Function.update_of_ne hwt]
      have h12_t : Function.update (T1 (T2 (σ, c, c'))).1 t (T1 (T2 (σ, c, c'))).2.2 =
          Function.update σ s c := by
        dsimp only [T1, T2]
        funext w
        by_cases hwt : w = t
        · subst hwt; simp [Function.update_of_ne hst.symm]
        · by_cases hws : w = s
          · subst hws; simp [Function.update_of_ne hst]
          · simp [Function.update_of_ne hwt, Function.update_of_ne hws]
      simp only [term, if_pos hp, if_pos hp1, if_pos hp2, if_pos hp12]
      rw [hμ1, hμ2, hμ12]
      rw [h12_s, h12_t]
      dsimp only [T1, T2]
      rw [hupd1, hupd2, hcomm]
      have hsq : 0 ≤ μ σ * (f σ - f (Function.update σ s c) -
          f (Function.update σ t c') + f (Function.update (Function.update σ t c') s c)) ^ 2 :=
        mul_nonneg (hμ σ) (sq_nonneg _)
      linarith
    · have hp1 : ¬ Good (T1 (σ, c, c')) := fun h => hp ((hT1_good_iff _).mp h)
      have hp2 : ¬ Good (T2 (σ, c, c')) := fun h => hp ((hT2_good_iff _).mp h)
      have hp12 : ¬ Good (T1 (T2 (σ, c, c'))) := fun h => hp2 ((hT1_good_iff _).mp h)
      simp [term, hp, hp1, hp2, hp12]
  have h4_eq : 4 * ∑ p, term p =
      ∑ p, (term p + term (T1 p) + term (T2 p) + term (T1 (T2 p))) := by
    simp_rw [sum_add_distrib]
    rw [← hsum_T1, ← hsum_T2, ← hsum_T12]
    ring
  linarith

theorem corollary_3_6 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S) (κ : ℝ) (f : (Fin n → Fin q) → ℝ) :
    ((q : ℝ) - deltaBar d η - κ * q) / 2 *
        ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
          (fun σ => ∑ s ∈ S, recolorGrad G f c σ s ^ 2) +
      ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
          (fun σ => ∑ s ∈ S, ∑ t ∈ S,
            (if G.Adj s t then (1 : ℝ) else 0) * recolorGrad G f c σ s * recolorGrad G f c σ t) ≤
    ∑ s ∈ S, MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f
        (fun x => ((availCount G x s : ℝ) - κ * q) * accelSingle G q s f x) +
      ∑ s ∈ S, ∑ t ∈ S, (if G.Adj s t then
        MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) (accelSingle G q s f) (accelSingle G q t f) else 0) := by
  have _ := hη; have _ := hη2; have _ := hC
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg (q := q) G
  have hdegS : ∀ s ∈ S, (G.degree s : ℝ) ≤ deltaBar d η := fun s hs =>
    deg_le_deltaBar_of_gb36 G hd hA hα (hS.2.1 hs)
  -- Piece 1: singleton diagonal terms
  have hpiece1 : ((q : ℝ) - deltaBar d η - κ * q) / 2 *
      ∑ c : Fin q, expect μ (fun σ => ∑ s ∈ S, recolorGrad G f c σ s ^ 2) ≤
      ∑ s ∈ S, MarkovMixing.innerPi μ f
        (fun x => ((availCount G x s : ℝ) - κ * q) * accelSingle G q s f x) := by
    have hLHS_swap : (∑ c : Fin q, expect μ (fun σ => ∑ s ∈ S, recolorGrad G f c σ s ^ 2)) =
        ∑ s ∈ S, ∑ c : Fin q, expect μ (fun σ => recolorGrad G f c σ s ^ 2) := by
      simp only [expect]
      have hx : ∀ c : Fin q, (∑ σ : Fin n → Fin q, μ σ * ∑ s ∈ S, recolorGrad G f c σ s ^ 2) =
          ∑ s ∈ S, ∑ σ : Fin n → Fin q, μ σ * recolorGrad G f c σ s ^ 2 := fun c => by
        simp_rw [mul_sum]; exact sum_comm
      rw [sum_congr rfl fun c _ => hx c, sum_comm]
    rw [hLHS_swap, mul_sum]
    refine sum_le_sum fun s hs => ?_
    have ha_ge : ∀ x : Fin n → Fin q, (q : ℝ) - deltaBar d η ≤ (availCount G x s : ℝ) := fun x => by
      have h1 := availCount_ge_q_sub_deg G x s
      have h2 := hdegS s hs
      linarith
    have hRHS_eq : MarkovMixing.innerPi μ f
        (fun x => ((availCount G x s : ℝ) - κ * q) * accelSingle G q s f x) =
        ∑ x, ((availCount G x s : ℝ) - κ * q) * (availCount G x s : ℝ) *
          (f x - SpinGirth5.condExp μ (univ.erase s) f x) ^ 2 * μ x := by
      have hfib : ∀ x y : Fin n → Fin q, (∀ w ∈ univ.erase s, y w = x w) →
          ((availCount G y s : ℝ) - κ * q) * (availCount G y s : ℝ) =
            ((availCount G x s : ℝ) - κ * q) * (availCount G x s : ℝ) := fun x y hxy => by
        rw [availCount_fiber_eq36 G s hxy]
      have hid : (fun x => ((availCount G x s : ℝ) - κ * q) * accelSingle G q s f x) =
          fun x => (((availCount G x s : ℝ) - κ * q) * (availCount G x s : ℝ)) *
            (f x - SpinGirth5.condExp μ (univ.erase s) f x) := by
        ext x; simp only [accelSingle, SpinGirth5.singleLap, SpinGirth5.heatBath]; ring
      rw [hid, innerPi_mul_sub_condExp_36 μ hμ (univ.erase s) _ f hfib]
    have hRHS_ge : ((q : ℝ) - deltaBar d η - κ * q) *
        MarkovMixing.innerPi μ f (accelSingle G q s f) ≤
        MarkovMixing.innerPi μ f
          (fun x => ((availCount G x s : ℝ) - κ * q) * accelSingle G q s f x) := by
      have hacc_eq : MarkovMixing.innerPi μ f (accelSingle G q s f) =
          ∑ x, (availCount G x s : ℝ) *
            (f x - SpinGirth5.condExp μ (univ.erase s) f x) ^ 2 * μ x := by
        have hid2 : accelSingle G q s f = fun x => (availCount G x s : ℝ) *
            (f x - SpinGirth5.condExp μ (univ.erase s) f x) := rfl
        rw [hid2]
        exact innerPi_mul_sub_condExp_36 μ hμ (univ.erase s) (fun x => (availCount G x s : ℝ)) f
          (fun x y hxy => by exact_mod_cast availCount_fiber_eq36 G s hxy)
      rw [hRHS_eq, hacc_eq, mul_sum]
      refine sum_le_sum fun x _ => ?_
      have hnn : 0 ≤ (availCount G x s : ℝ) *
          (f x - SpinGirth5.condExp μ (univ.erase s) f x) ^ 2 * μ x :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hμ x)
      have hle : (q : ℝ) - deltaBar d η - κ * q ≤ (availCount G x s : ℝ) - κ * q := by
        linarith [ha_ge x]
      calc ((q : ℝ) - deltaBar d η - κ * q) * ((availCount G x s : ℝ) *
            (f x - SpinGirth5.condExp μ (univ.erase s) f x) ^ 2 * μ x)
          ≤ ((availCount G x s : ℝ) - κ * q) * ((availCount G x s : ℝ) *
            (f x - SpinGirth5.condExp μ (univ.erase s) f x) ^ 2 * μ x) :=
            mul_le_mul_of_nonneg_right hle hnn
        _ = ((availCount G x s : ℝ) - κ * q) * (availCount G x s : ℝ) *
            (f x - SpinGirth5.condExp μ (univ.erase s) f x) ^ 2 * μ x := by ring
    rw [accelSingle_sq_eq_half_recolorGrad G f s] at hRHS_ge
    linarith
  -- Piece 2: adjacent singleton pairs
  have hpiece2 : (∑ c : Fin q, expect μ (fun σ => ∑ s ∈ S, ∑ t ∈ S,
        (if G.Adj s t then (1 : ℝ) else 0) * recolorGrad G f c σ s * recolorGrad G f c σ t)) ≤
      ∑ s ∈ S, ∑ t ∈ S, (if G.Adj s t then
        MarkovMixing.innerPi μ (accelSingle G q s f) (accelSingle G q t f) else 0) := by
    have hLHS_swap : (∑ c : Fin q, expect μ (fun σ => ∑ s ∈ S, ∑ t ∈ S,
        (if G.Adj s t then (1 : ℝ) else 0) * recolorGrad G f c σ s * recolorGrad G f c σ t)) =
        ∑ s ∈ S, ∑ t ∈ S, if G.Adj s t then
          ∑ c : Fin q, expect μ (fun σ => recolorGrad G f c σ s * recolorGrad G f c σ t) else 0 := by
      simp only [expect]
      have hx : ∀ c : Fin q, (∑ σ : Fin n → Fin q, μ σ * ∑ s ∈ S, ∑ t ∈ S,
          (if G.Adj s t then (1 : ℝ) else 0) * recolorGrad G f c σ s * recolorGrad G f c σ t) =
          ∑ s ∈ S, ∑ t ∈ S, ∑ σ : Fin n → Fin q,
            if G.Adj s t then μ σ * (recolorGrad G f c σ s * recolorGrad G f c σ t) else 0 := by
        intro c
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
      rw [sum_congr rfl fun c _ => hx c, sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      by_cases hadj : G.Adj s t
      · simp [hadj]
      · simp [hadj]
    rw [hLHS_swap]
    refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
    split_ifs with hadj
    · exact adj_pair_offdiag_nonneg G f hadj
    · rfl
  exact add_le_add hpiece1 hpiece2

end GnpColoring

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < GnpColoring.alphaW C d)
    (hS : GnpColoring.IsValidPartition G d η A C D S) (κ : ℝ) (f : (Fin n → Fin q) → ℝ) :
    ((q : ℝ) - GnpColoring.deltaBar d η - κ * q) / 2 *
        ∑ c : Fin q, GnpColoring.expect (MarkovMixing.properColoringDist G q)
          (fun σ => ∑ s ∈ S, GnpColoring.recolorGrad G f c σ s ^ 2) +
      ∑ c : Fin q, GnpColoring.expect (MarkovMixing.properColoringDist G q)
          (fun σ => ∑ s ∈ S, ∑ t ∈ S,
            (if G.Adj s t then (1 : ℝ) else 0) * GnpColoring.recolorGrad G f c σ s * GnpColoring.recolorGrad G f c σ t) ≤
    ∑ s ∈ S, MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f
        (fun x => ((GnpColoring.availCount G x s : ℝ) - κ * q) * GnpColoring.accelSingle G q s f x) +
      ∑ s ∈ S, ∑ t ∈ S, (if G.Adj s t then
        MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) (GnpColoring.accelSingle G q s f) (GnpColoring.accelSingle G q t f) else 0) :=
  GnpColoring.corollary_3_6 G q d η A C D S hd hη hη2 hA hC hα hS κ f
