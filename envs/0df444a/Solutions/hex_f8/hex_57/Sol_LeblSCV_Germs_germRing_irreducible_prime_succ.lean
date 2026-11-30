-- Prove2me | solution 1 for LeblSCV.Germs.germRing_irreducible_prime_succ
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:08:01.255012+00:00
-- url     : https://prove2.me/submissions/67b0c15e-c730-4013-bc36-02327943bb93

import Mathlib
import Definitions.hex_26.hex_45.Def_LeblSCV_Germs_holomorphicGerms
import Definitions.hex_d9.hex_e8.Def_LeblSCV_Germs_orderOfVanishing
import Definitions.hex_f8.hex_46.Def_LeblSCV_Germs_weierstrassPolynomial
import Definitions.hex_9d.hex_7e.Def_LeblSCV_Shared_polydisc
import Theorems.hex_86.hex_94.Thm_LeblSCV_Germs_weierstrass_preparation
import Theorems.hex_76.hex_8d.Thm_LeblSCV_Germs_weierstrass_division

open Filter Topology Set Metric Polynomial

noncomputable section

namespace M4Aux
open LeblSCV.Germs



section basics
variable {n : ℕ} {p : Fin n → ℂ}

/-- the germ of a function holomorphic near `p`. -/
def mkGerm (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) : GermRing n p :=
  ⟨(f : (𝓝 p).Germ ℂ), f, hf, rfl⟩

lemma mkGerm_val (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    (mkGerm f hf).1 = (f : (𝓝 p).Germ ℂ) := rfl

lemma exists_rep (g : GermRing n p) : ∃ f : (Fin n → ℂ) → ℂ,
    ∃ hf : (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z), g = mkGerm f hf := by
  obtain ⟨f, hf, hfg⟩ := g.2
  exact ⟨f, hf, Subtype.ext hfg.symm⟩

lemma germ_eq_iff (a b : GermRing n p) : a = b ↔ a.1 = b.1 := Subtype.ext_iff

lemma mkGerm_eq_iff {f g : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z) : mkGerm f hf = mkGerm g hg ↔ f =ᶠ[𝓝 p] g := by
  rw [germ_eq_iff, mkGerm_val, mkGerm_val, Filter.Germ.coe_eq]

lemma val_mul (a b : GermRing n p) : (a * b).1 = a.1 * b.1 := rfl
lemma val_add (a b : GermRing n p) : (a + b).1 = a.1 + b.1 := rfl
lemma val_sub (a b : GermRing n p) : (a - b).1 = a.1 - b.1 := rfl
lemma val_one : (1 : GermRing n p).1 = 1 := rfl
lemma val_zero : (0 : GermRing n p).1 = 0 := rfl

/-- evaluation of a germ at the base point. -/
noncomputable def ev (n : ℕ) (p : Fin n → ℂ) : GermRing n p →+* ℂ :=
  (Filter.Germ.valueRingHom).comp (holomorphicGerms n p).subtype

lemma ev_mkGerm (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    ev n p (mkGerm f hf) = f p := rfl

lemma isUnit_iff_ev (g : GermRing n p) : IsUnit g ↔ ev n p g ≠ 0 := by
  constructor
  · intro h
    exact (h.map (ev n p)).ne_zero
  · intro h
    obtain ⟨f, hf, rfl⟩ := exists_rep g
    rw [ev_mkGerm] at h
    have hc : ContinuousAt f p := hf.self_of_nhds.continuousAt
    have hne : ∀ᶠ z in 𝓝 p, f z ≠ 0 := hc.eventually_ne h
    have hinv : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (fun z => (f z)⁻¹) z := by
      filter_upwards [hf, hne] with z hz hz0
      exact hz.inv hz0
    refine isUnit_iff_exists_inv.2 ⟨mkGerm _ hinv, ?_⟩
    rw [germ_eq_iff, val_mul, mkGerm_val, mkGerm_val, val_one, ← Filter.Germ.coe_mul,
      ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
    filter_upwards [hne] with z hz
    simp [hz]

end basics

section identity

/-- identity theorem along a complex line inside a convex open set. -/
lemma eq_zero_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    (hBo : IsOpen B) (hBc : Convex ℝ B) {F : E → ℂ} (hF : DifferentiableOn ℂ F B) {a y : E}
    (ha : a ∈ B) (hy : y ∈ B) (hline : (fun t : ℂ => F (a + t • (y - a))) =ᶠ[𝓝 0] 0) :
    F y = 0 := by
  set ℓ : ℂ → E := fun t => a + t • (y - a) with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  set T := ℓ ⁻¹' B with hT
  have hTo : IsOpen T := hBo.preimage hℓc
  have hTc : Convex ℝ T := by
    intro t1 ht1 t2 ht2 s u hs hu hsu
    show ℓ (s • t1 + u • t2) ∈ B
    have key : ℓ (s • t1 + u • t2) = s • ℓ t1 + u • ℓ t2 := by
      simp only [hℓ]
      generalize y - a = w
      rw [add_smul, smul_assoc, smul_assoc, smul_add, smul_add]
      have : a = s • a + u • a := by rw [← add_smul, hsu, one_smul]
      conv_lhs => rw [this]
      abel
    rw [key]
    exact hBc ht1 ht2 hs hu hsu
  have h0 : (0 : ℂ) ∈ T := by simp [hT, hℓ, ha]
  have h1 : (1 : ℂ) ∈ T := by simp [hT, hℓ, hy]
  have hFℓ : AnalyticOnNhd ℂ (F ∘ ℓ) T :=
    (hF.comp (by fun_prop : Differentiable ℂ ℓ).differentiableOn (fun t ht => ht)).analyticOnNhd hTo
  have := hFℓ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hTc.isPreconnected h0 hline
  have e := this h1
  simpa [hℓ] using e

variable {n : ℕ} {p : Fin n → ℂ}

lemma exists_ball_of_rep {f : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    ∃ r > 0, DifferentiableOn ℂ f (ball p r) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 hf
  exact ⟨r, hr, fun z hz => (h z hz).differentiableWithinAt⟩

/-- if every complex line through `p` meets the zero set of `f` near `p`, then `f` vanishes
near `p`. -/
lemma eventuallyEq_zero_of_lines {f : (Fin n → ℂ) → ℂ}
    (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (hl : ∀ v : Fin n → ℂ, (fun t : ℂ => f (p + t • v)) =ᶠ[𝓝 0] 0) : f =ᶠ[𝓝 p] 0 := by
  obtain ⟨r, hr, hd⟩ := exists_ball_of_rep hf
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  exact eq_zero_of_line isOpen_ball (convex_ball p r) hd (mem_ball_self hr) hy (hl (y - p))

lemma exists_line_ne {f : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (hne : ¬ f =ᶠ[𝓝 p] 0) : ∃ v : Fin n → ℂ, ¬ (fun t : ℂ => f (p + t • v)) =ᶠ[𝓝 0] 0 := by
  by_contra h
  push_neg at h
  exact hne (eventuallyEq_zero_of_lines hf h)

instance germRing_nontrivial : Nontrivial (GermRing n p) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg (ev n p) h
    simp at this⟩⟩

lemma germRing_noZeroDivisors : NoZeroDivisors (GermRing n p) := by
  constructor
  intro a b hab
  obtain ⟨fa, hfa, rfl⟩ := exists_rep a
  obtain ⟨fb, hfb, rfl⟩ := exists_rep b
  have hprod : (fun z => fa z * fb z) =ᶠ[𝓝 p] 0 := by
    have := (germ_eq_iff _ _).1 hab
    rw [val_mul, mkGerm_val, mkGerm_val, val_zero, ← Filter.Germ.coe_mul,
      ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at this
    exact this
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hfa.and (hfb.and hprod))
  by_cases hall : ∀ z ∈ ball p r, fa z = 0
  · left
    rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    exact hall z hz
  · right
    push_neg at hall
    obtain ⟨a0, ha0, hfa0⟩ := hall
    have hcont : ContinuousAt fa a0 := (h a0 ha0).1.continuousAt
    have hbz : fb =ᶠ[𝓝 a0] 0 := by
      filter_upwards [hcont.eventually_ne hfa0, isOpen_ball.mem_nhds ha0] with z hz hzB
      have := (h z hzB).2.2
      simp only [Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_left hz
    have hdb : DifferentiableOn ℂ fb (ball p r) := fun z hz => (h z hz).2.1.differentiableWithinAt
    rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    refine eq_zero_of_line isOpen_ball (convex_ball p r) hdb ha0 hy ?_
    have ht : Tendsto (fun t : ℂ => a0 + t • (y - a0)) (𝓝 0) (𝓝 a0) := by
      have : Continuous (fun t : ℂ => a0 + t • (y - a0)) := by fun_prop
      simpa using this.tendsto 0
    exact ht.eventually hbz

theorem germRing_isDomain (n : ℕ) (p : Fin n → ℂ) : IsDomain (GermRing n p) := by
  haveI := germRing_noZeroDivisors (n := n) (p := p)
  exact NoZeroDivisors.to_isDomain _

end identity

section nu
variable {n : ℕ} {p : Fin n → ℂ}

lemma analyticAt_line {f : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (v : Fin n → ℂ) : AnalyticAt ℂ (fun t : ℂ => f (p + t • v)) 0 := by
  have ht : Tendsto (fun t : ℂ => p + t • v) (𝓝 0) (𝓝 p) := by
    have : Continuous (fun t : ℂ => p + t • v) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun t : ℂ => f (p + t • v)) t := by
    filter_upwards [ht.eventually hf] with t ht'
    exact ht'.comp t (by fun_prop)
  exact Complex.analyticAt_iff_eventually_differentiableAt.2 hev

/-- the measure used for well-foundedness of strict divisibility. -/
noncomputable def nu (g : GermRing n p) : ℕ∞ :=
  ⨅ (f : (Fin n → ℂ) → ℂ) (_ : (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) ∧
    ((f : (𝓝 p).Germ ℂ) = g.1)) (v : Fin n → ℂ), analyticOrderAt (fun t : ℂ => f (p + t • v)) 0

lemma ev_eq_zero_of_not_isUnit {x : GermRing n p} (hx : ¬ IsUnit x) : ev n p x = 0 := by
  by_contra h
  exact hx ((isUnit_iff_ev x).2 h)

lemma nu_lt_of_dvdNotUnit {a b : GermRing n p} (h : DvdNotUnit a b) : nu a < nu b := by
  obtain ⟨ha0, x, hx, rfl⟩ := h
  obtain ⟨fa, hfa, rfl⟩ := exists_rep a
  obtain ⟨fx, hfx, rfl⟩ := exists_rep x
  -- nu a is finite
  have hfa_ne : ¬ fa =ᶠ[𝓝 p] 0 := by
    intro h; apply ha0
    rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    exact h
  obtain ⟨v0, hv0⟩ := exists_line_ne hfa hfa_ne
  have hlt : nu (mkGerm fa hfa) < ⊤ := by
    refine lt_of_le_of_lt (iInf₂_le_of_le fa ⟨hfa, rfl⟩ (iInf_le _ v0)) ?_
    rw [lt_top_iff_ne_top, Ne, analyticOrderAt_eq_top]
    exact hv0
  -- lower bound
  have hle : nu (mkGerm fa hfa) + 1 ≤ nu (mkGerm fa hfa * mkGerm fx hfx) := by
    refine le_iInf₂ fun fb hfb => le_iInf fun v => ?_
    have heq : fb =ᶠ[𝓝 p] fun z => fa z * fx z := by
      have := hfb.2
      rw [val_mul, mkGerm_val, mkGerm_val, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq] at this
      exact this
    have ht : Tendsto (fun t : ℂ => p + t • v) (𝓝 0) (𝓝 p) := by
      have : Continuous (fun t : ℂ => p + t • v) := by fun_prop
      simpa using this.tendsto 0
    have heq' : (fun t : ℂ => fb (p + t • v)) =ᶠ[𝓝 0]
        (fun t : ℂ => fa (p + t • v)) * (fun t : ℂ => fx (p + t • v)) :=
      ht.eventually heq
    rw [analyticOrderAt_congr heq', analyticOrderAt_mul (analyticAt_line hfa v)
      (analyticAt_line hfx v)]
    have h1 : nu (mkGerm fa hfa) ≤ analyticOrderAt (fun t : ℂ => fa (p + t • v)) 0 :=
      iInf₂_le_of_le fa ⟨hfa, rfl⟩ (iInf_le _ v)
    have h2 : 1 ≤ analyticOrderAt (fun t : ℂ => fx (p + t • v)) 0 := by
      rw [ENat.one_le_iff_ne_zero, Ne, (analyticAt_line hfx v).analyticOrderAt_eq_zero]
      push_neg
      have := ev_eq_zero_of_not_isUnit hx
      rw [ev_mkGerm] at this
      simpa using this
    exact add_le_add h1 h2
  exact lt_of_lt_of_le (ENat.lt_add_one_iff (ne_top_of_lt hlt) |>.2 le_rfl) hle

theorem germRing_wfDvdMonoid (n : ℕ) (p : Fin n → ℂ) : WfDvdMonoid (GermRing n p) :=
  ⟨Subrelation.wf (fun h => nu_lt_of_dvdNotUnit h) (InvImage.wf nu wellFounded_lt)⟩

end nu

section pullback

/-- pulling back germs along a holomorphic map. -/
def pullback {m n : ℕ} (φ : (Fin m → ℂ) → (Fin n → ℂ)) (hφ : Differentiable ℂ φ)
    (q : Fin m → ℂ) (p : Fin n → ℂ) (hq : φ q = p) : GermRing n p →+* GermRing m q where
  toFun g := ⟨g.1.compTendsto φ (hq ▸ hφ.continuous.tendsto q), by
    obtain ⟨f, hf, hfg⟩ := g.2
    refine ⟨f ∘ φ, ?_, ?_⟩
    · have ht : Tendsto φ (𝓝 q) (𝓝 p) := hq ▸ hφ.continuous.tendsto q
      filter_upwards [ht.eventually hf] with z hz
      exact hz.comp z (hφ z)
    · rw [← hfg]; rfl⟩
  map_one' := rfl
  map_mul' a b := by
    obtain ⟨f, hf, rfl⟩ := exists_rep a
    obtain ⟨g, hg, rfl⟩ := exists_rep b
    rfl
  map_zero' := rfl
  map_add' a b := by
    obtain ⟨f, hf, rfl⟩ := exists_rep a
    obtain ⟨g, hg, rfl⟩ := exists_rep b
    rfl

lemma pullback_mkGerm {m n : ℕ} (φ : (Fin m → ℂ) → (Fin n → ℂ)) (hφ : Differentiable ℂ φ)
    (q : Fin m → ℂ) (p : Fin n → ℂ) (hq : φ q = p) (f : (Fin n → ℂ) → ℂ)
    (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    (pullback φ hφ q p hq (mkGerm f hf)).1 = ((f ∘ φ : (Fin m → ℂ) → ℂ) : (𝓝 q).Germ ℂ) := rfl

/-- pullbacks along mutually inverse holomorphic maps give a ring isomorphism. -/
def pullbackEquiv {n : ℕ} (φ ψ : (Fin n → ℂ) → (Fin n → ℂ)) (hφ : Differentiable ℂ φ)
    (hψ : Differentiable ℂ ψ) (hφψ : ∀ z, φ (ψ z) = z) (hψφ : ∀ z, ψ (φ z) = z)
    (q p : Fin n → ℂ) (hq : φ q = p) : GermRing n p ≃+* GermRing n q :=
  RingEquiv.ofRingHom (pullback φ hφ q p hq)
    (pullback ψ hψ p q (by rw [← hq, hψφ]))
    (by
      ext g
      obtain ⟨f, hf, rfl⟩ := exists_rep g
      show ((f ∘ ψ) ∘ φ : (Fin n → ℂ) → ℂ) = (f : (𝓝 q).Germ ℂ)
      congr 1
      funext z; simp [hψφ])
    (by
      ext g
      obtain ⟨f, hf, rfl⟩ := exists_rep g
      show ((f ∘ φ) ∘ ψ : (Fin n → ℂ) → ℂ) = (f : (𝓝 p).Germ ℂ)
      congr 1
      funext z; simp [hφψ])

theorem germRing_equiv_zero (n : ℕ) (p : Fin n → ℂ) :
    Nonempty (GermRing n p ≃+* GermRing n 0) :=
  ⟨pullbackEquiv (fun z => z + p) (fun z => z - p) (by fun_prop) (by fun_prop)
    (fun z => by simp) (fun z => by simp) 0 p (by simp)⟩

end pullback


/-- equality at a point from equality on a punctured neighborhood, for continuous functions. -/
lemma eq_of_eventuallyEq_nhdsNE {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a)
    (hg : ContinuousAt g a) (h : f =ᶠ[𝓝[≠] a] g) : f a = g a :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)





variable {d : ℕ}

/-! ### coordinates -/

/-- `(z', z_n) ↦ z`. -/
def Φ0 (d : ℕ) : (Fin d → ℂ) × ℂ → (Fin (d + 1) → ℂ) := fun p => Fin.snoc p.1 p.2
/-- `z ↦ (z', z_n)`. -/
def Ψ0 (d : ℕ) : (Fin (d + 1) → ℂ) → (Fin d → ℂ) × ℂ := fun z => (Fin.init z, z (Fin.last d))

lemma Ψ0_Φ0 (p : (Fin d → ℂ) × ℂ) : Ψ0 d (Φ0 d p) = p := by
  simp [Ψ0, Φ0, Fin.init_snoc, Fin.snoc_last]

lemma Φ0_Ψ0 (z : Fin (d + 1) → ℂ) : Φ0 d (Ψ0 d z) = z := by
  simp [Ψ0, Φ0, Fin.snoc_init_self]

lemma Ψ0_zero : Ψ0 d 0 = 0 := by
  simp only [Ψ0]; ext <;> simp [Fin.init]

lemma Φ0_zero : Φ0 d 0 = 0 := by
  rw [← Ψ0_zero (d := d), Φ0_Ψ0]

lemma Ψ0_differentiable : Differentiable ℂ (Ψ0 d) := by
  refine Differentiable.prodMk ?_ ?_
  · exact differentiable_pi.2 fun i => differentiable_apply _
  · exact differentiable_apply _

lemma Φ0_differentiable : Differentiable ℂ (Φ0 d) := by
  refine differentiable_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [Φ0, Fin.snoc_last]; fun_prop
  | cast j => simp only [Φ0, Fin.snoc_castSucc]; fun_prop

lemma Φ0_continuous : Continuous (Φ0 d) := Φ0_differentiable.continuous
lemma Ψ0_continuous : Continuous (Ψ0 d) := Ψ0_differentiable.continuous

lemma tendsto_Ψ0 : Tendsto (Ψ0 d) (𝓝 0) (𝓝 0) := by
  have := Ψ0_continuous.tendsto (0 : Fin (d + 1) → ℂ)
  rwa [Ψ0_zero] at this

lemma tendsto_Φ0 : Tendsto (Φ0 d) (𝓝 0) (𝓝 0) := by
  have := Φ0_continuous.tendsto (0 : (Fin d → ℂ) × ℂ)
  rwa [Φ0_zero] at this

/-- germ of a function on `ℂ^{d} × ℂ` holomorphic on an open neighbourhood of 0. -/
lemma ev_diff_comp_Ψ0 {V : Set ((Fin d → ℂ) × ℂ)} (hV : IsOpen V) (h0 : (0 : (Fin d → ℂ) × ℂ) ∈ V)
    {u : (Fin d → ℂ) × ℂ → ℂ} (hu : DifferentiableOn ℂ u V) :
    ∀ᶠ z in 𝓝 (0 : Fin (d + 1) → ℂ), DifferentiableAt ℂ (u ∘ Ψ0 d) z := by
  filter_upwards [tendsto_Ψ0.eventually (hV.mem_nhds h0)] with z hz
  exact (hu.differentiableAt (hV.mem_nhds hz)).comp z (Ψ0_differentiable z)

lemma ev_diff_of_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}
    (hV : IsOpen V) {x : E} (h0 : x ∈ V) {u : E → ℂ} (hu : DifferentiableOn ℂ u V) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ u z := by
  filter_upwards [hV.mem_nhds h0] with z hz
  exact hu.differentiableAt (hV.mem_nhds hz)

lemma exists_open_of_eventually {E : Type*} [TopologicalSpace E] {x : E} {P : E → Prop}
    (h : ∀ᶠ z in 𝓝 x, P z) : ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ ∀ z ∈ N, P z := by
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 h
  exact ⟨t, hto, hxt, ht⟩

/-! ### the embedding `𝒪_d[X] → 𝒪_{d+1}` -/

/-- `𝒪_d → 𝒪_{d+1}`, `a ↦ a ∘ init`. -/
def iotaA (d : ℕ) : GermRing d 0 →+* GermRing (d + 1) 0 :=
  pullback (Fin.init) (differentiable_pi.2 fun i => differentiable_apply _) 0 0 (by
    ext i; simp [Fin.init])

/-- the last coordinate as a germ. -/
def zlast (d : ℕ) : GermRing (d + 1) 0 :=
  mkGerm (fun z => z (Fin.last d)) (Eventually.of_forall fun z => differentiableAt_apply _ _)

/-- `𝒪_d[X] → 𝒪_{d+1}`, `X ↦ z_{d+1}`. -/
def iota (d : ℕ) : (GermRing d 0)[X] →+* GermRing (d + 1) 0 :=
  Polynomial.eval₂RingHom (iotaA d) (zlast d)

lemma iota_C (a : GermRing d 0) : iota d (C a) = iotaA d a := by simp [iota]
lemma iota_X : iota d X = zlast d := by simp [iota]

lemma ev_iotaA (a : GermRing d 0) : ev (d + 1) 0 (iotaA d a) = ev d 0 a := by
  obtain ⟨f, hf, rfl⟩ := exists_rep a
  show f (Fin.init (0 : Fin (d + 1) → ℂ)) = f 0
  congr 1

lemma ev_iota (P : (GermRing d 0)[X]) :
    ev (d + 1) 0 (iota d P) = (P.map (ev d 0)).eval 0 := by
  have : (ev (d + 1) 0).comp (iota d) = (Polynomial.evalRingHom 0).comp (mapRingHom (ev d 0)) := by
    apply Polynomial.ringHom_ext'
    · ext a; simp [iota_C, ev_iotaA]
    · simp [iota_X, zlast, ev_mkGerm]
  exact congrArg (fun φ => φ P) this

/-- explicit representative of the image of `∑ C b_l X^l`. -/
lemma iota_sum_val {k : ℕ} (b : Fin k → (Fin d → ℂ) → ℂ)
    (hb : ∀ l, ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), DifferentiableAt ℂ (b l) x) :
    (iota d (∑ l : Fin k, C (mkGerm (b l) (hb l)) * X ^ (l : ℕ))).1 =
      ((fun z : Fin (d + 1) → ℂ => ∑ l : Fin k, b l (Ψ0 d z).1 * (Ψ0 d z).2 ^ (l : ℕ)) :
        (𝓝 (0 : Fin (d + 1) → ℂ)).Germ ℂ) := by
  rw [map_sum]
  simp only [map_mul, map_pow, iota_C, iota_X]
  rw [AddSubmonoidClass.coe_finset_sum]
  have : ((fun z : Fin (d + 1) → ℂ => ∑ l : Fin k, b l (Ψ0 d z).1 * (Ψ0 d z).2 ^ (l : ℕ)) :
        (𝓝 (0 : Fin (d + 1) → ℂ)).Germ ℂ) =
      Filter.Germ.coeRingHom _ (∑ l : Fin k, (fun z : Fin (d + 1) → ℂ =>
        b l (Ψ0 d z).1 * (Ψ0 d z).2 ^ (l : ℕ))) := by
    congr 1; funext z; simp
  rw [this, map_sum]
  rfl

lemma iota_Xpow_val (k : ℕ) :
    (iota d (X ^ k)).1 = ((fun z : Fin (d + 1) → ℂ => (Ψ0 d z).2 ^ k) :
      (𝓝 (0 : Fin (d + 1) → ℂ)).Germ ℂ) := by
  rw [map_pow, iota_X]
  rfl

/-- a monic polynomial with coefficients vanishing at the origin is a Weierstrass polynomial. -/
lemma exists_wp_of_poly (P : (GermRing d 0)[X]) (hP : P.Monic)
    (hc : ∀ l < P.natDegree, ev d 0 (P.coeff l) = 0) :
    ∃ (U' : Set (Fin d → ℂ)) (c : Fin P.natDegree → (Fin d → ℂ) → ℂ),
      IsWeierstrassPolynomial U' c ∧
      (iota d P).1 = ((fun z => weierstrassPolyFun c (Ψ0 d z)) :
        (𝓝 (0 : Fin (d + 1) → ℂ)).Germ ℂ) := by
  set k := P.natDegree
  have hrep : ∀ l : Fin k, ∃ f : (Fin d → ℂ) → ℂ,
      ∃ hf : (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), DifferentiableAt ℂ f z), P.coeff l = mkGerm f hf :=
    fun l => exists_rep _
  choose c hc' hcP using hrep
  have hall : ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), ∀ l, DifferentiableAt ℂ (c l) x :=
    eventually_all.2 hc'
  obtain ⟨U', hU'o, h0U', hU'⟩ := exists_open_of_eventually hall
  refine ⟨U', c, ⟨hU'o, h0U', fun l => ⟨fun x hx => (hU' x hx l).differentiableWithinAt, ?_⟩⟩, ?_⟩
  · have := hc l l.isLt
    rw [hcP l, ev_mkGerm] at this
    exact this
  · have hsum : P = X ^ k + ∑ l : Fin k, C (mkGerm (c l) (hc' l)) * X ^ (l : ℕ) := by
      conv_lhs => rw [hP.as_sum]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) k]
      exact Finset.sum_congr rfl fun l _ => by rw [hcP l]
    rw [hsum, map_add, val_add, iota_Xpow_val, iota_sum_val, ← Filter.Germ.coe_add]
    rfl

/-! ### germ-level division -/

theorem germ_div_exists (P : (GermRing d 0)[X]) (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : ∀ l < P.natDegree, ev d 0 (P.coeff l) = 0) (g : GermRing (d + 1) 0) :
    ∃ (q : GermRing (d + 1) 0) (r : (GermRing d 0)[X]),
      r.degree < P.natDegree ∧ g = q * iota d P + iota d r := by
  obtain ⟨U', c, hWP, hιP⟩ := exists_wp_of_poly P hP hc
  obtain ⟨G, hG, rfl⟩ := exists_rep g
  obtain ⟨N, hNo, h0N, hN⟩ := exists_open_of_eventually hG
  set W := Φ0 d ⁻¹' N
  have hWo : IsOpen W := hNo.preimage Φ0_continuous
  have h0W : (0 : (Fin d → ℂ) × ℂ) ∈ W := by simp [W, Φ0_zero, h0N]
  have hfW : DifferentiableOn ℂ (G ∘ Φ0 d) W := fun p hp =>
    ((hN _ hp).comp p (Φ0_differentiable p)).differentiableWithinAt
  obtain ⟨V, hVo, h0V, hVW, _, q, r, hq, _, ⟨b, hb, hrb⟩, hfqr, _⟩ :=
    weierstrass_division hk W hWo h0W (G ∘ Φ0 d) hfW U' c hWP
  have hfst : IsOpen (Prod.fst '' V) := isOpenMap_fst V hVo
  have h0fst : (0 : Fin d → ℂ) ∈ Prod.fst '' V := ⟨0, h0V, rfl⟩
  have hbev : ∀ l, ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), DifferentiableAt ℂ (b l) x := fun l =>
    ev_diff_of_open hfst h0fst (hb l)
  refine ⟨mkGerm (q ∘ Ψ0 d) (ev_diff_comp_Ψ0 hVo h0V hq),
    ∑ l : Fin P.natDegree, C (mkGerm (b l) (hbev l)) * X ^ (l : ℕ), degree_sum_fin_lt _, ?_⟩
  rw [germ_eq_iff, val_add, val_mul, hιP, iota_sum_val, mkGerm_val, mkGerm_val,
    ← Filter.Germ.coe_mul, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
  filter_upwards [tendsto_Ψ0.eventually (hVo.mem_nhds h0V)] with z hz
  have := hfqr _ hz
  simp only [Function.comp, Φ0_Ψ0] at this
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp]
  rw [this, hrb _ hz]

theorem germ_div_unique (P : (GermRing d 0)[X]) (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : ∀ l < P.natDegree, ev d 0 (P.coeff l) = 0) (r : (GermRing d 0)[X])
    (hr : r.degree < P.natDegree) (Q : GermRing (d + 1) 0) (h : iota d r = Q * iota d P) :
    r = 0 := by
  obtain ⟨U', c, hWP, hιP⟩ := exists_wp_of_poly P hP hc
  have hrep : ∀ l : Fin P.natDegree, ∃ f : (Fin d → ℂ) → ℂ,
      ∃ hf : (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), DifferentiableAt ℂ f z), r.coeff l = mkGerm f hf :=
    fun l => exists_rep _
  choose b hb' hbr using hrep
  have hrsum : r = ∑ l : Fin P.natDegree, C (mkGerm (b l) (hb' l)) * X ^ (l : ℕ) := by
    by_cases hr0 : r = 0
    · subst hr0
      symm; apply Finset.sum_eq_zero; intro l _
      have := hbr l; rw [coeff_zero] at this; rw [← this]; simp
    have hnd : r.natDegree < P.natDegree := (natDegree_lt_iff_degree_lt hr0).2 hr
    conv_lhs => rw [as_sum_range' r P.natDegree hnd]
    rw [← Fin.sum_univ_eq_sum_range (fun i => monomial i (r.coeff i)) P.natDegree]
    exact Finset.sum_congr rfl fun l _ => by rw [hbr l, C_mul_X_pow_eq_monomial]
  obtain ⟨QF, hQF, rfl⟩ := exists_rep Q
  -- the equation as functions near 0
  have heq := (germ_eq_iff _ _).1 h
  rw [hrsum] at heq
  rw [iota_sum_val, val_mul, mkGerm_val, hιP, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq] at heq
  obtain ⟨N, hNo, h0N, hN⟩ := exists_open_of_eventually (hQF.and heq)
  have hball : ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), ∀ l, DifferentiableAt ℂ (b l) x :=
    eventually_all.2 hb'
  obtain ⟨U'', hU''o, h0U'', hU''⟩ := exists_open_of_eventually hball
  set W := Φ0 d ⁻¹' N ∩ (U'' ×ˢ univ)
  have hWo : IsOpen W := (hNo.preimage Φ0_continuous).inter (hU''o.prod isOpen_univ)
  have h0W : (0 : (Fin d → ℂ) × ℂ) ∈ W := ⟨by simp [Φ0_zero, h0N], h0U'', trivial⟩
  obtain ⟨V, hVo, h0V, hVW, _, q, r', hq, hr', _, hfqr, huniq⟩ :=
    weierstrass_division hk W hWo h0W (fun _ => 0) (differentiableOn_const _) U' c hWP
  set R : (Fin d → ℂ) × ℂ → ℂ := fun p => ∑ l : Fin P.natDegree, b l p.1 * p.2 ^ (l : ℕ)
  have hRd : DifferentiableOn ℂ R V := by
    apply DifferentiableOn.fun_sum; intro l _
    refine DifferentiableOn.mul ?_ (by fun_prop)
    exact fun p hp => ((hU'' p.1 (hVW hp).2.1 l).comp p differentiableAt_fst).differentiableWithinAt
  have hQd : DifferentiableOn ℂ (QF ∘ Φ0 d) V := fun p hp =>
    (((hN _ (hVW hp).1).1).comp p (Φ0_differentiable p)).differentiableWithinAt
  -- two decompositions of 0
  have h1 := huniq 0 0 (differentiableOn_const _) (differentiableOn_const _)
    ⟨fun _ _ => 0, fun _ => differentiableOn_const _, fun z _ => by simp⟩
    (fun z _ => by simp)
  have h2 := huniq (QF ∘ Φ0 d) (fun p => -R p) hQd hRd.neg
    ⟨fun l x => -b l x, fun l => (DifferentiableOn.neg (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := hx
        exact (hU'' p.1 (hVW hp).2.1 l).differentiableWithinAt)),
      fun z _ => by simp [R, Finset.sum_neg_distrib]⟩
    (fun z hz => by
      have := (hN _ (hVW hz).1).2
      simp only [Pi.mul_apply, Function.comp, Ψ0_Φ0] at this
      simp only [Function.comp, R]
      rw [this]; ring)
  have hR0 : ∀ p ∈ V, R p = 0 := by
    intro p hp
    have e1 := h1.2 hp
    have e2 := h2.2 hp
    simp only at e1 e2
    rw [← e2] at e1
    simp only [Pi.zero_apply] at e1
    linear_combination e1
  -- coefficients vanish
  obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 hVo 0 h0V
  have hcoef : ∀ x ∈ ball (0 : Fin d → ℂ) η, ∀ l : Fin P.natDegree, b l x = 0 := by
    intro x hx l
    set pol : ℂ[X] := ∑ j : Fin P.natDegree, C (b j x) * X ^ (j : ℕ)
    have hpol : pol = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (fun w hw => ?_) (infinite_of_mem_nhds (0 : ℂ)
        (ball_mem_nhds (0 : ℂ) hη))
      show pol.IsRoot w
      have hpV : (x, w) ∈ V := hηV (by
        rw [mem_ball_zero_iff, Prod.norm_def]
        exact max_lt (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hw))
      have := hR0 _ hpV
      simp only [IsRoot.def, pol, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
      exact this
    have := congrArg (fun p => p.coeff l) hpol
    simp only [coeff_zero] at this
    rw [← this, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
    · simp
  rw [hrsum]
  apply Finset.sum_eq_zero
  intro l _
  have : mkGerm (b l) (hb' l) = 0 := by
    rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη)] with x hx
    exact hcoef x hx l
  rw [this]; simp

/-! ### germ-level preparation -/

lemma orderOfVanishing_of_analyticOrderAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {k : ℕ}
    (h : analyticOrderAt g 0 = k) : orderOfVanishing g 0 = k := by
  have h1 : (k : ℕ∞) ≤ analyticOrderAt g 0 := le_of_eq h.symm
  have h2 : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt g 0 := by
    rw [h]; exact_mod_cast Nat.not_succ_le_self k
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg] at h1 h2
  push_neg at h2
  obtain ⟨i, hi, hne⟩ := h2
  have hik : i = k := by
    rcases Nat.lt_or_ge i k with h3 | h3
    · exact absurd (h1 i h3) hne
    · omega
  subst hik
  have hF : ∀ j, iteratedFDeriv ℂ j g 0 = 0 ↔ iteratedDeriv j g 0 = 0 := fun j => by
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]
  unfold orderOfVanishing
  apply le_antisymm
  · exact iInf₂_le i (fun e => hne ((hF i).1 e))
  · refine le_iInf₂ fun j hj => ?_
    have : i ≤ j := by
      by_contra hji; push_neg at hji
      exact hj ((hF j).2 (h1 j hji))
    exact_mod_cast this

lemma snoc_zero_eq (w : ℂ) : (Fin.snoc (0 : Fin d → ℂ) w : Fin (d + 1) → ℂ) = Φ0 d (0, w) := rfl

theorem germ_prep (F : (Fin (d + 1) → ℂ) → ℂ) (hF : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z)
    (hF0 : F 0 = 0) (hreg : ¬ (fun w : ℂ => F (Fin.snoc (0 : Fin d → ℂ) w)) =ᶠ[𝓝 0] 0) :
    ∃ (P : (GermRing d 0)[X]) (u : GermRing (d + 1) 0), P.Monic ∧ 1 ≤ P.natDegree ∧
      (∀ l < P.natDegree, ev d 0 (P.coeff l) = 0) ∧ IsUnit u ∧
      mkGerm F hF = u * iota d P := by
  obtain ⟨N, hNo, h0N, hN⟩ := exists_open_of_eventually hF
  set U := Φ0 d ⁻¹' N
  have hUo : IsOpen U := hNo.preimage Φ0_continuous
  have h0U : (0 : (Fin d → ℂ) × ℂ) ∈ U := by simp [U, Φ0_zero, h0N]
  have hfU : DifferentiableOn ℂ (F ∘ Φ0 d) U := fun p hp =>
    ((hN _ hp).comp p (Φ0_differentiable p)).differentiableWithinAt
  set g0 : ℂ → ℂ := fun w => (F ∘ Φ0 d) (0, w)
  have hg0 : AnalyticAt ℂ g0 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.2
    have ht : Tendsto (fun w : ℂ => ((0 : Fin d → ℂ), w)) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun w : ℂ => ((0 : Fin d → ℂ), w)) := by fun_prop
      exact this.tendsto 0
    filter_upwards [ht.eventually (hUo.mem_nhds h0U)] with w hw
    exact (hfU.differentiableAt (hUo.mem_nhds hw)).comp w (by fun_prop)
  have hg0ne : ¬ g0 =ᶠ[𝓝 0] 0 := by
    intro h; apply hreg
    filter_upwards [h] with w hw
    simpa [g0, Function.comp, snoc_zero_eq] using hw
  have hnt : analyticOrderAt g0 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]; exact hg0ne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hnt
  have hk1 : 1 ≤ k := by
    by_contra h0; push_neg at h0
    have hk0 : k = 0 := by omega
    subst hk0
    have := (hg0.analyticOrderAt_eq_zero).1 hk.symm
    apply this
    have hz : Φ0 d ((0 : Fin d → ℂ), (0 : ℂ)) = 0 := Φ0_zero
    simp only [g0, Function.comp, hz, hF0]
  have hord := orderOfVanishing_of_analyticOrderAt hg0 hk.symm
  have hf0 : (F ∘ Φ0 d) 0 = 0 := by simp [Function.comp, Φ0_zero, hF0]
  obtain ⟨a', ρ', a, ρ, hρ', hρ, h0V, hVU, u, c, hu, hune, hWP, hfu, _, _⟩ :=
    weierstrass_preparation U hUo h0U (F ∘ Φ0 d) hfU hf0 k hk1 hord
  set V := LeblSCV.Shared.polydisc a' ρ' ×ˢ Metric.ball a ρ
  have hVo : IsOpen V := hWP.1.prod isOpen_ball
  have hcev : ∀ l, ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), DifferentiableAt ℂ (c l) x := fun l =>
    ev_diff_of_open hWP.1 hWP.2.1 (hWP.2.2 l).1
  set P : (GermRing d 0)[X] := X ^ k + ∑ l : Fin k, C (mkGerm (c l) (hcev l)) * X ^ (l : ℕ)
  have hPm : P.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hPd : P.natDegree = k := by
    simp only [P]
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]; exact degree_sum_fin_lt _
  have hPc : ∀ l < P.natDegree, ev d 0 (P.coeff l) = 0 := by
    intro l hl
    rw [hPd] at hl
    have : P.coeff l = mkGerm (c ⟨l, hl⟩) (hcev _) := by
      simp only [P, coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt hl), zero_add, finset_sum_coeff,
        coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨l, hl⟩]
      · simp
      · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
      · simp
    rw [this, ev_mkGerm]
    exact (hWP.2.2 _).2
  refine ⟨P, mkGerm (u ∘ Ψ0 d) (ev_diff_comp_Ψ0 hVo h0V hu), hPm, hPd ▸ hk1, hPc, ?_, ?_⟩
  · rw [isUnit_iff_ev, ev_mkGerm]
    simp only [Function.comp, Ψ0_zero]
    exact hune 0 h0V
  · rw [germ_eq_iff, val_mul, mkGerm_val, mkGerm_val, map_add, val_add, iota_Xpow_val,
      iota_sum_val, ← Filter.Germ.coe_add, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    filter_upwards [tendsto_Ψ0.eventually (hVo.mem_nhds h0V)] with z hz
    have := hfu _ hz
    simp only [Function.comp, Φ0_Ψ0] at this
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp]
    rw [this]
    rfl

/-! ### shear -/

lemma exists_dir_last {F : (Fin (d + 1) → ℂ) → ℂ} (hF : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z)
    (hne : ¬ F =ᶠ[𝓝 0] 0) : ∃ v : Fin (d + 1) → ℂ, v (Fin.last d) = 1 ∧
      ¬ (fun t : ℂ => F (t • v)) =ᶠ[𝓝 0] 0 := by
  by_contra h
  push_neg at h
  apply hne
  obtain ⟨r, hr, hd⟩ := exists_ball_of_rep hF
  have hzero_ne : ∀ y ∈ ball (0 : Fin (d + 1) → ℂ) r, y (Fin.last d) ≠ 0 → F y = 0 := by
    intro y hy hyl
    set v := (y (Fin.last d))⁻¹ • y
    have hv : v (Fin.last d) = 1 := by simp [v, hyl]
    have hl := h v hv
    refine eq_zero_of_line isOpen_ball (convex_ball 0 r) hd (mem_ball_self hr) hy ?_
    have ht : Tendsto (fun t : ℂ => t * y (Fin.last d)) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun t : ℂ => t * y (Fin.last d)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ht.eventually hl] with t ht'
    have : (0 : Fin (d + 1) → ℂ) + t • (y - 0) = (t * y (Fin.last d)) • v := by
      simp only [zero_add, sub_zero, v, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hyl, mul_one]
    rw [this]; exact ht'
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  by_cases hyl : y (Fin.last d) = 0
  · set e : Fin (d + 1) → ℂ := Pi.single (Fin.last d) 1
    have hc : ContinuousAt (fun s : ℂ => F (y + s • e)) 0 := by
      have h1 : ContinuousAt F y := (hd.differentiableAt (isOpen_ball.mem_nhds hy)).continuousAt
      have h2 : ContinuousAt (fun s : ℂ => y + s • e) 0 := by fun_prop
      exact ContinuousAt.comp_of_eq h1 h2 (by simp)
    have hmem : ∀ᶠ s in 𝓝 (0 : ℂ), y + s • e ∈ ball (0 : Fin (d + 1) → ℂ) r := by
      have : Continuous (fun s : ℂ => y + s • e) := by fun_prop
      have ht := this.tendsto 0
      simp only [zero_smul, add_zero] at ht
      exact ht.eventually (isOpen_ball.mem_nhds hy)
    have := eq_of_eventuallyEq_nhdsNE (f := fun s : ℂ => F (y + s • e)) (g := fun _ => 0) hc
      continuousAt_const (by
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hs0
        have hs0' : s ≠ 0 := hs0
        apply hzero_ne _ hs
        simp [e, hyl, hs0'])
    simpa using this
  · exact hzero_ne y hy hyl

/-- the shear `z ↦ z + z_n a` with `a_n = 0`. -/
def shear (a : Fin (d + 1) → ℂ) : (Fin (d + 1) → ℂ) → (Fin (d + 1) → ℂ) :=
  fun z => z + z (Fin.last d) • a

lemma shear_differentiable (a : Fin (d + 1) → ℂ) : Differentiable ℂ (shear a) := by
  unfold shear; fun_prop

lemma shear_inv (a : Fin (d + 1) → ℂ) (ha : a (Fin.last d) = 0) (z : Fin (d + 1) → ℂ) :
    shear (-a) (shear a z) = z := by
  simp [shear, ha]

lemma shear_inv' (a : Fin (d + 1) → ℂ) (ha : a (Fin.last d) = 0) (z : Fin (d + 1) → ℂ) :
    shear a (shear (-a) z) = z := by
  simp [shear, ha]

theorem exists_regular (f : GermRing (d + 1) 0) (hf : f ≠ 0) :
    ∃ Θ : GermRing (d + 1) 0 ≃+* GermRing (d + 1) 0, ∃ F : (Fin (d + 1) → ℂ) → ℂ,
      ∃ hF : (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z), Θ f = mkGerm F hF ∧
      ¬ (fun w : ℂ => F (Fin.snoc (0 : Fin d → ℂ) w)) =ᶠ[𝓝 0] 0 := by
  obtain ⟨F0, hF0, rfl⟩ := exists_rep f
  have hne : ¬ F0 =ᶠ[𝓝 0] 0 := by
    intro h; apply hf
    rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    exact h
  obtain ⟨v, hv1, hv⟩ := exists_dir_last hF0 hne
  set e : Fin (d + 1) → ℂ := Pi.single (Fin.last d) 1
  set a := v - e
  have ha : a (Fin.last d) = 0 := by simp [a, e, hv1]
  have hs0 : shear a 0 = 0 := by simp [shear]
  let Θ := pullbackEquiv (shear a) (shear (-a)) (shear_differentiable a)
    (shear_differentiable (-a)) (shear_inv' a ha) (shear_inv a ha) 0 0 hs0
  have hsnoc : ∀ w : ℂ, (Fin.snoc (0 : Fin d → ℂ) w : Fin (d + 1) → ℂ) = w • e := by
    intro w
    ext i
    induction i using Fin.lastCases with
    | last => simp [e]
    | cast j => simp [e, Fin.snoc_castSucc, Pi.single_apply, (Fin.castSucc_lt_last j).ne]
  have hshear : ∀ w : ℂ, shear a (Fin.snoc (0 : Fin d → ℂ) w) = w • v := by
    intro w
    rw [hsnoc]
    simp only [shear, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same, mul_one, a]
    rw [smul_sub]; abel
  have hFd : ∀ᶠ z in 𝓝 (0 : Fin (d + 1) → ℂ), DifferentiableAt ℂ (F0 ∘ shear a) z := by
    have ht : Tendsto (shear a) (𝓝 0) (𝓝 0) := by
      have := (shear_differentiable a).continuous.tendsto 0
      rwa [hs0] at this
    filter_upwards [ht.eventually hF0] with z hz
    exact hz.comp z (shear_differentiable a z)
  refine ⟨Θ, F0 ∘ shear a, hFd, rfl, ?_⟩
  simp only [Function.comp, hshear]
  exact hv





variable {d : ℕ}

lemma map_ev_eq_X_pow (P : (GermRing d 0)[X]) (hPm : P.Monic)
    (hPc : ∀ l < P.natDegree, ev d 0 (P.coeff l) = 0) :
    P.map (ev d 0) = X ^ P.natDegree := by
  ext n
  rw [coeff_map, coeff_X_pow]
  rcases lt_trichotomy n P.natDegree with h | h | h
  · rw [hPc n h, if_neg h.ne]
  · subst h; rw [if_pos rfl, ← leadingCoeff, hPm.leadingCoeff, map_one]
  · rw [coeff_eq_zero_of_natDegree_lt h, map_zero, if_neg h.ne']

lemma not_isUnit_iota (P Q : (GermRing d 0)[X]) (hPm : P.Monic)
    (hPc : ∀ l < P.natDegree, ev d 0 (P.coeff l) = 0) (hQP : Q ∣ P)
    (hlc : IsUnit Q.leadingCoeff) (hdeg : 1 ≤ Q.natDegree) : ¬ IsUnit (iota d Q) := by
  haveI := germRing_isDomain d 0
  rw [isUnit_iff_ev, ev_iota, not_not]
  have hlc' : ev d 0 Q.leadingCoeff ≠ 0 := (hlc.map (ev d 0)).ne_zero
  have hdm : (Q.map (ev d 0)).natDegree = Q.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hlc'
  have hdpos : 0 < (Q.map (ev d 0)).degree := by
    rw [natDegree_pos_iff_degree_pos.symm]; omega
  obtain ⟨r, hr⟩ := Complex.exists_root hdpos
  have hdvd : Q.map (ev d 0) ∣ X ^ P.natDegree := by
    rw [← map_ev_eq_X_pow P hPm hPc]; exact Polynomial.map_dvd _ hQP
  obtain ⟨T, hT⟩ := hdvd
  have : r ^ P.natDegree = 0 := by
    have := congrArg (eval r) hT
    rw [eval_mul, hr, zero_mul, eval_pow, eval_X] at this
    exact this
  have hr0 : r = 0 := pow_eq_zero_iff (by
    intro h0
    have := natDegree_le_of_dvd hQP hPm.ne_zero
    omega) |>.1 this
  have := hr.eq_zero
  rwa [hr0] at this

theorem prime_of_regular [IsDomain (GermRing d 0)] [UniqueFactorizationMonoid (GermRing d 0)]
    (F : (Fin (d + 1) → ℂ) → ℂ) (hF : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z)
    (hreg : ¬ (fun w : ℂ => F (Fin.snoc (0 : Fin d → ℂ) w)) =ᶠ[𝓝 0] 0)
    (hirr : Irreducible (mkGerm F hF)) : Prime (mkGerm F hF) := by
  haveI : IsDomain (GermRing (d + 1) 0) := germRing_isDomain _ _
  have hF0 : F 0 = 0 := by
    have := ev_eq_zero_of_not_isUnit hirr.not_isUnit
    rwa [ev_mkGerm] at this
  obtain ⟨P, u, hPm, hPk, hPc, hu, hfu⟩ := germ_prep F hF hF0 hreg
  rw [hfu] at hirr ⊢
  -- `P` is irreducible in `𝒪_d[X]`
  have hPirr : Irreducible P := by
    refine ⟨fun hunit => ?_, fun Q1 Q2 hQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hunit; omega
    · by_contra hcon
      push_neg at hcon
      have hlc : Q1.leadingCoeff * Q2.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hQ, hPm.leadingCoeff]
      have hlc1 : IsUnit Q1.leadingCoeff := isUnit_iff_exists_inv.2 ⟨_, hlc⟩
      have hlc2 : IsUnit Q2.leadingCoeff := isUnit_iff_exists_inv'.2 ⟨_, hlc⟩
      have hdeg : ∀ Q : (GermRing d 0)[X], IsUnit Q.leadingCoeff → ¬ IsUnit Q →
          1 ≤ Q.natDegree := by
        intro Q hQl hQu
        by_contra h; push_neg at h
        have h0 : Q.natDegree = 0 := by omega
        apply hQu
        rw [eq_C_of_natDegree_eq_zero h0]
        apply isUnit_C.2
        have : Q.leadingCoeff = Q.coeff 0 := by rw [leadingCoeff, h0]
        rwa [← this]
      have hn1 := not_isUnit_iota P Q1 hPm hPc ⟨Q2, hQ⟩ hlc1 (hdeg Q1 hlc1 hcon.1)
      have hn2 := not_isUnit_iota P Q2 hPm hPc ⟨Q1, by rw [hQ, mul_comm]⟩ hlc2
        (hdeg Q2 hlc2 hcon.2)
      rcases hirr.isUnit_or_isUnit (show u * iota d P = (u * iota d Q1) * iota d Q2 by
        rw [hQ, map_mul, mul_assoc]) with h | h
      · exact hn1 (isUnit_of_mul_isUnit_right h)
      · exact hn2 h
  have hPprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.1 hPirr
  -- `ι P` is prime in `𝒪_{d+1}`
  have hιprime : Prime (iota d P) := by
    refine ⟨fun h0 => hirr.ne_zero (by rw [h0, mul_zero]), fun hunit =>
      hirr.not_isUnit (hu.mul hunit), fun g h hgh => ?_⟩
    obtain ⟨w, hw⟩ := hgh
    obtain ⟨q1, r1, hr1, hg⟩ := germ_div_exists P hPm hPk hPc g
    obtain ⟨q2, r2, hr2, hh⟩ := germ_div_exists P hPm hPk hPc h
    set t := (r1 * r2) %ₘ P
    set s := (r1 * r2) /ₘ P
    have hts : t + P * s = r1 * r2 := modByMonic_add_div _ _
    have hιt : iota d t = (w - q1 * q2 * iota d P - q1 * iota d r2 - q2 * iota d r1 - iota d s) *
        iota d P := by
      have e1 : iota d t = iota d (r1 * r2) - iota d P * iota d s := by
        rw [← hts, map_add, map_mul]; ring
      rw [e1, map_mul]
      have e2 : iota d r1 * iota d r2 = g * h - iota d P * (q1 * q2 * iota d P +
          q1 * iota d r2 + q2 * iota d r1) := by
        rw [hg, hh]; ring
      rw [e2, hw]; ring
    have htd : t.degree < P.natDegree := by
      have := degree_modByMonic_lt (r1 * r2) hPm
      rwa [degree_eq_natDegree hPm.ne_zero] at this
    have ht0 : t = 0 := germ_div_unique P hPm hPk hPc t htd _ hιt
    have hPdvd : P ∣ r1 * r2 := (modByMonic_eq_zero_iff_dvd hPm).1 ht0
    rcases hPprime.2.2 r1 r2 hPdvd with h1 | h1
    · left
      rw [hg]
      exact dvd_add (dvd_mul_left _ _) (map_dvd (iota d) h1)
    · right
      rw [hh]
      exact dvd_add (dvd_mul_left _ _) (map_dvd (iota d) h1)
  have hassoc : Associated (iota d P) (u * iota d P) :=
    ⟨hu.unit, by rw [mul_comm]; rfl⟩
  exact hassoc.prime hιprime

theorem irreducible_prime_step (d : ℕ)
    (hA : ∃ _ : IsDomain (GermRing d 0), UniqueFactorizationMonoid (GermRing d 0))
    (f : GermRing (d + 1) 0) (hf : Irreducible f) : Prime f := by
  obtain ⟨hdomA, hufdA⟩ := hA
  obtain ⟨Θ, F, hF, hΘf, hreg⟩ := exists_regular f hf.ne_zero
  rw [← MulEquiv.prime_iff Θ]
  have hirr : Irreducible (Θ f) := (MulEquiv.irreducible_iff Θ).2 hf
  rw [hΘf] at hirr ⊢
  exact prime_of_regular F hF hreg hirr


end M4Aux

end

open LeblSCV.Germs in
theorem solution (d : ℕ)
    (hA : ∃ _ : IsDomain (GermRing d 0), UniqueFactorizationMonoid (GermRing d 0))
    (f : GermRing (d + 1) 0) (hf : Irreducible f) : Prime f :=
  M4Aux.irreducible_prime_step d hA f hf
