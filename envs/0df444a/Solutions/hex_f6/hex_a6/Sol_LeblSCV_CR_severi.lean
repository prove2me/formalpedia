-- Prove2me | solution 1 for LeblSCV.CR.severi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:10:41.541041+00:00
-- url     : https://prove2.me/submissions/10a6380c-837d-43b6-b6b9-aacc67507483

import Mathlib
import Definitions.hex_ba.hex_86.Def_LeblSCV_CR_IsRealAnalyticHypersurface
import Definitions.hex_43.hex_22.Def_LeblSCV_CR_IsSmoothCRFunction
import Theorems.hex_64.hex_6a.Thm_LeblSCV_CR_eqOn_of_eqOn_real
import Theorems.hex_71.hex_da.Thm_LeblSCV_CR_complexification_local

set_option autoImplicit false

open scoped Topology

namespace LeblSCV.CR.SeveriAux

/-- Identity theorem on the real points, for an arbitrary finite index type. -/
lemma eq_zero_of_real {I : Type} [Fintype I] (N : Set (I → ℂ)) (hN : IsOpen N)
    (hNc : IsConnected N) (h : (I → ℂ) → ℂ) (hh : DifferentiableOn ℂ h N)
    (x₀ : I → ℝ) (hx₀ : (fun i => (x₀ i : ℂ)) ∈ N)
    (h0 : ∀ x : I → ℝ, (fun i => (x i : ℂ)) ∈ N → h (fun i => (x i : ℂ)) = 0) :
    ∀ ξ ∈ N, h ξ = 0 := by
  classical
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let T : (Fin (Fintype.card I) → ℂ) ≃L[ℂ] (I → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ e).toContinuousLinearEquiv
  have hT : ∀ w i, T w i = w (e i) := fun w i => rfl
  have hpre : T ⁻¹' N = T.symm '' N := (T.image_symm_eq_preimage N).symm
  have key := LeblSCV.CR.eqOn_of_eqOn_real (T ⁻¹' N) (hN.preimage T.continuous)
    (by rw [hpre]; exact hNc.image _ T.symm.continuous.continuousOn)
    ⟨LeblSCV.CR.realEmbed (fun a => x₀ (e.symm a)), by
      refine ⟨?_, _, rfl⟩
      show T _ ∈ N
      convert hx₀ using 1
      ext i; simp [hT, LeblSCV.CR.realEmbed]⟩
    (h ∘ T) 0 (hh.comp T.differentiableOn (fun z hz => hz)) (differentiableOn_const 0)
    (by
      rintro z ⟨hz, y, rfl⟩
      have : T (LeblSCV.CR.realEmbed y) = fun i => ((fun i => y (e i)) i : ℂ) := by
        ext i; simp [hT, LeblSCV.CR.realEmbed]
      simp only [Function.comp_apply, Pi.zero_apply]
      rw [this]
      exact h0 _ (by rw [← this]; exact hz))
  intro ξ hξ
  have := key (show T.symm ξ ∈ T ⁻¹' N by simpa using hξ)
  simpa using this

/-- A function on a convex open set whose derivative vanishes in the direction `b - a` takes the
same value at `a` and `b`. -/
lemma const_of_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E → ℂ) (B : Set E) (hB : IsOpen B) (hBc : Convex ℝ B) (hK : DifferentiableOn ℂ K B)
    (a b : E) (ha : a ∈ B) (hb : b ∈ B) (hd : ∀ ζ ∈ B, fderiv ℂ K ζ (b - a) = 0) :
    K a = K b := by
  let g : ℝ → ℂ := fun t => K (a + t • (b - a))
  have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, a + t • (b - a) ∈ B := fun t ht =>
    hBc.add_smul_sub_mem ha hb ht
  have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have hK' : HasFDerivAt K (fderiv ℂ K (a + t • (b-a))) (a + t • (b - a)) :=
      (hK.differentiableAt (hB.mem_nhds (hseg t ht))).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => a + t • (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
    have := (hK'.restrictScalars ℝ).comp_hasDerivAt t hline
    rw [ContinuousLinearMap.coe_restrictScalars', hd _ (hseg t ht)] at this
    exact this
  have hc := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := 1)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have := hc 1 (by simp)
  simpa [g] using this.symm

variable {n : ℕ}

/-- `z ↦ (realCoord i z : ℂ)_i`, an `ℝ`-linear map. -/
noncomputable def reRC : (Fin n → ℂ) →L[ℝ] (Fin n × Bool → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM ∘L
    ((if i.2 then Complex.imCLM else Complex.reCLM) ∘L ContinuousLinearMap.proj i.1)

lemma reRC_apply (z : Fin n → ℂ) (i : Fin n × Bool) : reRC z i = (realCoord i z : ℂ) := by
  obtain ⟨l, b⟩ := i
  cases b <;> simp [reRC, realCoord]

/-- The holomorphic coordinates `z_l = y_{(l,0)} + i y_{(l,1)}`. -/
noncomputable def Zc : (Fin n × Bool → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun l =>
    ContinuousLinearMap.proj (l, false) + Complex.I • ContinuousLinearMap.proj (l, true)

/-- The antiholomorphic coordinates `ζ_l = y_{(l,0)} - i y_{(l,1)}`. -/
noncomputable def Zsc : (Fin n × Bool → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun l =>
    ContinuousLinearMap.proj (l, false) - Complex.I • ContinuousLinearMap.proj (l, true)

lemma Zc_apply (y : Fin n × Bool → ℂ) (l : Fin n) :
    Zc y l = y (l, false) + Complex.I * y (l, true) := by simp [Zc]

lemma Zsc_apply (y : Fin n × Bool → ℂ) (l : Fin n) :
    Zsc y l = y (l, false) - Complex.I * y (l, true) := by simp [Zsc]

lemma reRC_single_one (l : Fin n) :
    reRC (Pi.single l (1 : ℂ)) = Pi.single (l, false) (1 : ℂ) := by
  ext ⟨m, b⟩
  rw [reRC_apply]
  by_cases hm : m = l
  · subst hm; cases b <;> simp [realCoord]
  · cases b <;> simp [realCoord, hm]

lemma reRC_single_I (l : Fin n) :
    reRC (Pi.single l Complex.I) = Pi.single (l, true) (1 : ℂ) := by
  ext ⟨m, b⟩
  rw [reRC_apply]
  by_cases hm : m = l
  · subst hm; cases b <;> simp [realCoord]
  · cases b <;> simp [realCoord, hm]

/-- Wirtinger derivatives of `F(z) = 𝔊(x, y)` with `𝔊` holomorphic in the complexified real
coordinates: for `a` with vanishing holomorphic part, `∑ ā_l ∂F/∂z̄_l = D𝔊 a`. -/
lemma wirtinger_of_cx (G : (Fin n × Bool → ℂ) → ℂ) (F : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ)
    (hG : DifferentiableAt ℂ G (reRC q)) (hF : F =ᶠ[𝓝 q] fun z => G (reRC z))
    (a : Fin n × Bool → ℂ) (ha : Zc a = 0) :
    ∑ l, Zsc a l * wirtingerZbar F l q = fderiv ℂ G (reRC q) a := by
  have hD : fderiv ℝ F q = (fderiv ℂ G (reRC q)).restrictScalars ℝ ∘L reRC := by
    rw [hF.fderiv_eq]
    exact ((hG.hasFDerivAt.restrictScalars ℝ).comp q reRC.hasFDerivAt).fderiv
  have hw : ∀ l, wirtingerZbar F l q = fderiv ℂ G (reRC q)
      ((1/2 : ℂ) • (Pi.single (l, false) 1 + Complex.I • Pi.single (l, true) 1)) := by
    intro l
    simp only [wirtingerZbar, hD, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', reRC_single_one, reRC_single_I, map_smul,
      map_add, smul_eq_mul]
  simp_rw [hw, ← smul_eq_mul (a := Zsc a _), ← map_smul, ← map_sum]
  congr 1
  have hal : ∀ l, a (l, false) = - (Complex.I * a (l, true)) := by
    intro l
    have := congrFun ha l
    rw [Zc_apply] at this
    simpa using eq_neg_of_add_eq_zero_left this
  ext ⟨l, b⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Zsc_apply]
  rw [Finset.sum_eq_single l]
  · cases b
    · simp only [Pi.single_eq_same, ne_eq, Prod.mk.injEq, Bool.false_eq_true, and_false,
        not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero, mul_one, hal l]
      ring
    · simp only [ne_eq, Prod.mk.injEq, Bool.true_eq_false, and_false, not_false_eq_true,
        Pi.single_eq_of_ne, Pi.single_eq_same, zero_add, mul_one, hal l]
      ring_nf; rw [Complex.I_sq]; ring
  · intro m _ hm
    cases b <;> simp [Ne.symm hm]
  · simp

end LeblSCV.CR.SeveriAux

open scoped Topology ContDiff

namespace LeblSCV.CR.SeveriAux

/-- `(ξ, t) ↦ update ξ s t` as a continuous linear map. -/
noncomputable def updL {I : Type} [Fintype I] [DecidableEq I] (s : I) :
    (I → ℂ) × ℂ →L[ℂ] (I → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    if i = s then ContinuousLinearMap.snd ℂ (I → ℂ) ℂ
    else (ContinuousLinearMap.proj i) ∘L ContinuousLinearMap.fst ℂ (I → ℂ) ℂ

lemma updL_apply {I : Type} [Fintype I] [DecidableEq I] (s : I) (v : (I → ℂ) × ℂ) :
    updL s v = Function.update v.1 s v.2 := by
  ext i
  by_cases h : i = s
  · subst h; simp [updL]
  · simp [updL, h]

/-- Holomorphic implicit function theorem in the form needed: inverting
`ξ ↦ update ξ s (Ψ ξ)` near `x₀` when `∂Ψ/∂ξ_s (x₀) ≠ 0`. -/
lemma ift_package {I : Type} [Fintype I] [DecidableEq I] (s : I) (Ψ : (I → ℂ) → ℂ)
    (x₀ : I → ℂ) (hΨ : AnalyticAt ℂ Ψ x₀) (hc : fderiv ℂ Ψ x₀ (Pi.single s 1) ≠ 0) :
    ∃ (Q : (I → ℂ) → (I → ℂ)) (D : Set (I → ℂ)), IsOpen D ∧
      Function.update x₀ s (Ψ x₀) ∈ D ∧ AnalyticOnNhd ℂ Q D ∧
      Q (Function.update x₀ s (Ψ x₀)) = x₀ ∧
      (∀ ζ ∈ D, Function.update (Q ζ) s (Ψ (Q ζ)) = ζ) ∧
      (∀ᶠ ξ in 𝓝 x₀, Q (Function.update ξ s (Ψ ξ)) = ξ) := by
  set P₀ := Function.update x₀ s (Ψ x₀) with hP₀
  set u : (I → ℂ) × ℂ := (P₀, x₀ s) with hu
  let fI : (I → ℂ) × ℂ → ℂ := fun v => Ψ (updL s v) - v.1 s
  have hL₁u : updL s u = x₀ := by
    rw [updL_apply]; simp [u, P₀]
  have hfu : fI u = 0 := by
    simp only [fI, hL₁u]; simp [u, P₀]
  have hfa : AnalyticAt ℂ fI u := by
    have h1 : AnalyticAt ℂ (fun v => Ψ (updL s v)) u := by
      have : AnalyticAt ℂ Ψ (updL s u) := by rw [hL₁u]; exact hΨ
      exact this.comp ((updL s).analyticAt u)
    have h2 : AnalyticAt ℂ (fun v : (I → ℂ) × ℂ => v.1 s) u :=
      ((ContinuousLinearMap.proj s) ∘L ContinuousLinearMap.fst ℂ (I → ℂ) ℂ).analyticAt u
    exact h1.sub h2
  have hcd : ContDiffAt ℂ ω fI u := hfa.contDiffAt
  have hderiv : fderiv ℂ fI u = fderiv ℂ Ψ x₀ ∘L updL s -
      (ContinuousLinearMap.proj s) ∘L ContinuousLinearMap.fst ℂ (I → ℂ) ℂ := by
    have h1 : HasFDerivAt (fun v => Ψ (updL s v)) (fderiv ℂ Ψ x₀ ∘L updL s) u := by
      have : HasFDerivAt Ψ (fderiv ℂ Ψ x₀) (updL s u) := by
        rw [hL₁u]; exact hΨ.differentiableAt.hasFDerivAt
      exact this.comp u (updL s).hasFDerivAt
    exact (h1.sub ((ContinuousLinearMap.proj s) ∘L
      ContinuousLinearMap.fst ℂ (I → ℂ) ℂ).hasFDerivAt).fderiv
  have hinv : (fderiv ℂ fI u ∘L ContinuousLinearMap.inr ℂ (I → ℂ) ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hc), ?_⟩
    apply ContinuousLinearMap.ext_ring
    rw [hderiv]
    have h01 : updL s ((0 : I → ℂ), (1:ℂ)) = Pi.single s 1 := by
      rw [updL_apply]; ext i
      by_cases h : i = s
      · subst h; simp
      · simp [h]
    simp [h01]
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set σ := hcd.implicitFunction pn hinv with hσ
  have hσ0 : σ P₀ = x₀ s := hcd.implicitFunction_apply_self pn hinv
  have hσeq : ∀ᶠ ζ in 𝓝 P₀, fI (ζ, σ ζ) = fI u := hcd.eventually_apply_implicitFunction pn hinv
  have hσiff : ∀ᶠ v in 𝓝 u, fI v = fI u ↔ σ v.1 = v.2 :=
    hcd.eventually_apply_eq_iff_implicitFunction pn hinv
  have hσcd : ContDiffAt ℂ ω σ P₀ := hcd.contDiffAt_implicitFunction pn hinv
  have hσan : ∀ᶠ ζ in 𝓝 P₀, AnalyticAt ℂ σ ζ :=
    (hσcd.eventually (by simp)).mono fun ζ h => h.analyticAt
  obtain ⟨D, hDp, hDo, hP₀D⟩ := eventually_nhds_iff.mp (hσeq.and hσan)
  refine ⟨fun ζ => Function.update ζ s (σ ζ), D, hDo, hP₀D, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    have h1 : AnalyticAt ℂ (fun ζ : I → ℂ => (ζ, σ ζ)) ζ :=
      (analyticAt_id).prod (hDp ζ hζ).2
    have := AnalyticAt.comp (g := updL s) ((updL s).analyticAt _) h1
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [updL_apply]
  · simp [hσ0, P₀]
  · intro ζ hζ
    have h := (hDp ζ hζ).1
    rw [hfu] at h
    simp only [fI, updL_apply, sub_eq_zero] at h
    rw [h]; simp
  · have hcont : ContinuousAt (fun ξ : I → ℂ => (Function.update ξ s (Ψ ξ), ξ s)) x₀ := by
      have h1 : ContinuousAt (fun ξ : I → ℂ => updL s (ξ, Ψ ξ)) x₀ :=
        (updL s).continuous.continuousAt.comp
          (continuousAt_id.prodMk hΨ.continuousAt)
      have h1' : ContinuousAt (fun ξ : I → ℂ => Function.update ξ s (Ψ ξ)) x₀ := by
        refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
        simp [updL_apply]
      exact h1'.prodMk (continuous_apply s).continuousAt
    have hmem : Filter.Tendsto (fun ξ : I → ℂ => (Function.update ξ s (Ψ ξ), ξ s)) (𝓝 x₀) (𝓝 u) := by
      have := hcont.tendsto
      simpa [u, P₀] using this
    filter_upwards [hmem.eventually hσiff] with ξ hξ
    have hz : fI (Function.update ξ s (Ψ ξ), ξ s) = fI u := by
      rw [hfu]; simp [fI, updL_apply]
    have := hξ.mp hz
    show Function.update (Function.update ξ s (Ψ ξ)) s (σ (Function.update ξ s (Ψ ξ))) = ξ
    rw [this]; simp

end LeblSCV.CR.SeveriAux

open scoped Topology ContDiff

namespace LeblSCV.CR.SeveriAux

variable {n : ℕ}

/-- index type of the real coordinates other than `j`. -/
abbrev Idx (j : Fin n × Bool) := {i : Fin n × Bool // i ≠ j}

/-- `re x` for a real vector. -/
def cre {I : Type} (x : I → ℝ) : I → ℂ := fun i => (x i : ℂ)

lemma ne_of_fst_ne {j : Fin n × Bool} {l : Fin n} (h : l ≠ j.1) (b : Bool) : (l, b) ≠ j :=
  fun e => h (congrArg Prod.fst e)

/-- the companion real coordinate `(k, ¬b)` of `j = (k, b)`. -/
def sstar (j : Fin n × Bool) : Idx j :=
  ⟨(j.1, !j.2), fun e => by have := congrArg Prod.snd e; simp at this⟩

/-- complexified graph map `ξ ↦ (ξ, φᶜ(ξ))`. -/
noncomputable def yhat (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ) :
    Fin n × Bool → ℂ :=
  fun i => if h : i = j then φc ξ else ξ ⟨i, h⟩

/-- restriction to the coordinates other than `j`. -/
noncomputable def restr (j : Fin n × Bool) : (Fin n × Bool → ℂ) →L[ℂ] (Idx j → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.1

lemma restr_apply (j : Fin n × Bool) (y : Fin n × Bool → ℂ) (i : Idx j) :
    restr j y i = y i.1 := rfl

lemma restr_yhat (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ) :
    restr j (yhat j φc ξ) = ξ := by
  ext i; simp [restr_apply, yhat, i.2]

lemma yhat_j (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ) :
    yhat j φc ξ j = φc ξ := by simp [yhat]

/-- complexified defining function. -/
noncomputable def Rhat (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (y : Fin n × Bool → ℂ) : ℂ :=
  φc (restr j y) - y j

lemma Rhat_yhat (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ) :
    Rhat j φc (yhat j φc ξ) = 0 := by
  simp [Rhat, restr_yhat, yhat_j]

/-- derivative of `yhat`. -/
noncomputable def yhatD (j : Fin n × Bool) (L : (Idx j → ℂ) →L[ℂ] ℂ) :
    (Idx j → ℂ) →L[ℂ] (Fin n × Bool → ℂ) :=
  ContinuousLinearMap.pi fun i => if h : i = j then L else ContinuousLinearMap.proj ⟨i, h⟩

lemma yhat_hasFDerivAt (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ)
    (hφ : DifferentiableAt ℂ φc ξ) :
    HasFDerivAt (yhat j φc) (yhatD j (fderiv ℂ φc ξ)) ξ := by
  rw [show yhat j φc = fun ξ i => (fun i ξ => yhat j φc ξ i) i ξ from rfl]
  refine hasFDerivAt_pi.mpr (fun i => ?_)
  by_cases h : i = j
  · subst h
    simp only [yhat, dite_true, yhatD]
    exact hφ.hasFDerivAt
  · simp only [yhat, h, dite_false, yhatD]
    exact hasFDerivAt_apply (𝕜 := ℂ) (⟨i, h⟩ : Idx j) ξ

lemma yhat_analyticAt (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ)
    (hφ : AnalyticAt ℂ φc ξ) : AnalyticAt ℂ (yhat j φc) ξ := by
  rw [show yhat j φc = fun ξ i => (fun i ξ => yhat j φc ξ i) i ξ from rfl]
  refine analyticAt_pi_iff.mpr (fun i => ?_)
  by_cases h : i = j
  · subst h; simpa [yhat] using hφ
  · simp only [yhat, h, dite_false]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx j => ℂ) ⟨i, h⟩).analyticAt ξ

/-- the `w`-coordinate `Ψ = z_k ∘ yhat`. -/
noncomputable def Psi (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ) : ℂ :=
  Zc (yhat j φc ξ) j.1

/-- the coordinate change `ξ ↦ update ξ s* Ψ(ξ)`. -/
noncomputable def Pmap (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ) :
    Idx j → ℂ :=
  Function.update ξ (sstar j) (Psi j φc ξ)

/-- holomorphic coordinates read off in the new chart. -/
noncomputable def Zp (j : Fin n × Bool) : (Idx j → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun l =>
    if h : l = j.1 then ContinuousLinearMap.proj (sstar j)
    else ContinuousLinearMap.proj (⟨(l, false), ne_of_fst_ne h false⟩ : Idx j) +
      Complex.I • ContinuousLinearMap.proj (⟨(l, true), ne_of_fst_ne h true⟩ : Idx j)

lemma sstar_ne {j : Fin n × Bool} {l : Fin n} (h : l ≠ j.1) (b : Bool)
    (hb : (l, b) ≠ j) : (⟨(l, b), hb⟩ : Idx j) ≠ sstar j := by
  intro e
  have := congrArg (fun i : Idx j => i.1.1) e
  simp [sstar] at this
  exact h this

lemma Zp_Pmap (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ : Idx j → ℂ) :
    Zp j (Pmap j φc ξ) = Zc (yhat j φc ξ) := by
  ext l
  by_cases h : l = j.1
  · subst h; simp [Zp, Pmap, Psi]
  · simp only [Zp, h, dite_false, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Zc_apply]
    rw [Pmap, Function.update_of_ne (sstar_ne h false _), Function.update_of_ne (sstar_ne h true _)]
    simp [yhat, ne_of_fst_ne h]

/-- a linear section of `Zp`. -/
noncomputable def iota0 (j : Fin n × Bool) : (Fin n → ℂ) →L[ℂ] (Idx j → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    if i = sstar j then ContinuousLinearMap.proj j.1
    else if i.1.2 = false then ContinuousLinearMap.proj i.1.1 else 0

lemma Zp_iota0 (j : Fin n × Bool) (w : Fin n → ℂ) : Zp j (iota0 j w) = w := by
  ext l
  by_cases h : l = j.1
  · subst h; simp [Zp, iota0]
  · simp only [Zp, h, dite_false, ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, iota0]
    rw [if_neg (sstar_ne h false _), if_neg (sstar_ne h true _)]
    simp

/-- `(y_{(l,0)} + i y_{(l,1)})_l` for real `y`. -/
noncomputable def fromRC : (Fin n × Bool → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun l =>
    Complex.ofRealCLM ∘L ContinuousLinearMap.proj (l, false) +
      Complex.I • (Complex.ofRealCLM ∘L ContinuousLinearMap.proj (l, true))

lemma fromRC_apply (y : Fin n × Bool → ℝ) (l : Fin n) :
    fromRC y l = (y (l, false) : ℂ) + Complex.I * (y (l, true) : ℂ) := by
  simp [fromRC]

lemma Zc_cre (y : Fin n × Bool → ℝ) : Zc (cre y) = fromRC y := by
  ext l; simp [Zc_apply, fromRC_apply, cre]

lemma realCoord_fromRC (y : Fin n × Bool → ℝ) (i : Fin n × Bool) :
    realCoord i (fromRC y) = y i := by
  obtain ⟨l, b⟩ := i
  cases b <;> simp [realCoord, fromRC_apply]

lemma reRC_fromRC (y : Fin n × Bool → ℝ) : reRC (fromRC y) = cre y := by
  ext i; simp [reRC_apply, realCoord_fromRC, cre]

lemma fromRC_rc (z : Fin n → ℂ) : fromRC (fun i => realCoord i z) = z := by
  ext l; apply Complex.ext <;> simp [fromRC_apply, realCoord]

lemma reRC_eq_cre (z : Fin n → ℂ) : reRC z = cre (fun i => realCoord i z) := by
  ext i; simp [reRC_apply, cre]

/-- real graph map. -/
noncomputable def extR (j : Fin n × Bool) (φ : (Idx j → ℝ) → ℝ) (x : Idx j → ℝ) :
    Fin n × Bool → ℝ :=
  fun i => if h : i = j then φ x else x ⟨i, h⟩

/-- the point of the hypersurface over `x`. -/
noncomputable def qOf (j : Fin n × Bool) (φ : (Idx j → ℝ) → ℝ) (x : Idx j → ℝ) : Fin n → ℂ :=
  fromRC (extR j φ x)

lemma yhat_cre (j : Fin n × Bool) (φ : (Idx j → ℝ) → ℝ) (φc : (Idx j → ℂ) → ℂ)
    (x : Idx j → ℝ) (hx : φc (cre x) = φ x) : yhat j φc (cre x) = cre (extR j φ x) := by
  ext i
  by_cases h : i = j
  · subst h; simp [yhat, extR, cre, hx]
  · simp [yhat, extR, cre, h]

lemma reRC_qOf (j : Fin n × Bool) (φ : (Idx j → ℝ) → ℝ) (x : Idx j → ℝ) :
    reRC (qOf j φ x) = cre (extR j φ x) := reRC_fromRC _

lemma otherRealCoords_qOf (j : Fin n × Bool) (φ : (Idx j → ℝ) → ℝ) (x : Idx j → ℝ) :
    otherRealCoords j (qOf j φ x) = x := by
  ext i; simp [otherRealCoords, qOf, realCoord_fromRC, extR, i.2]

lemma realCoord_qOf (j : Fin n × Bool) (φ : (Idx j → ℝ) → ℝ) (x : Idx j → ℝ) :
    realCoord j (qOf j φ x) = φ x := by
  simp [qOf, realCoord_fromRC, extR]

lemma qOf_otherRealCoords (j : Fin n × Bool) (φ : (Idx j → ℝ) → ℝ) (z : Fin n → ℂ)
    (hz : realCoord j z = φ (otherRealCoords j z)) : qOf j φ (otherRealCoords j z) = z := by
  conv_rhs => rw [← fromRC_rc z]
  unfold qOf
  congr 1
  ext i
  by_cases h : i = j
  · subst h; simp [extR, hz]
  · simp [extR, h, otherRealCoords]

end LeblSCV.CR.SeveriAux

open scoped Topology ContDiff

namespace LeblSCV.CR.SeveriAux

variable {n : ℕ}

/-- `realCoord i` as a real-linear map. -/
noncomputable def rcL (i : Fin n × Bool) : (Fin n → ℂ) →L[ℝ] ℝ :=
  (if i.2 then Complex.imCLM else Complex.reCLM) ∘L ContinuousLinearMap.proj i.1

lemma rcL_apply (i : Fin n × Bool) (z : Fin n → ℂ) : rcL i z = realCoord i z := by
  obtain ⟨l, b⟩ := i; cases b <;> simp [rcL, realCoord]

/-- `otherRealCoords j` as a real-linear map. -/
noncomputable def ocL (j : Fin n × Bool) : (Fin n → ℂ) →L[ℝ] (Idx j → ℝ) :=
  ContinuousLinearMap.pi fun i => rcL i.1

lemma ocL_apply (j : Fin n × Bool) (z : Fin n → ℂ) : ocL j z = otherRealCoords j z := by
  ext i; simp [ocL, rcL_apply, otherRealCoords]

lemma restr_reRC (j : Fin n × Bool) (z : Fin n → ℂ) :
    restr j (reRC z) = cre (otherRealCoords j z) := by
  ext i; simp [restr_apply, reRC_apply, cre, otherRealCoords]

lemma dist_cre {I : Type} [Fintype I] (x y : I → ℝ) : dist (cre x) (cre y) = dist x y := by
  simp only [dist_pi_def, cre, Complex.isometry_ofReal.nndist_eq]

lemma cre_add_smul {I : Type} (x v : I → ℝ) (t : ℝ) :
    cre x + (t : ℂ) • cre v = cre (x + t • v) := by
  ext i; simp [cre]

/-- the graph function is a local defining function. -/
lemma isLocalDef {M : Set (Fin n → ℂ)} {j : Fin n × Bool} {V : Set (Fin n → ℂ)}
    {W : Set (Idx j → ℝ)} {φ : (Idx j → ℝ) → ℝ} (hV : IsOpen V) (hφ : IsRealAnalyticOn W φ)
    (hVW : ∀ z ∈ V, otherRealCoords j z ∈ W)
    (hMV : M ∩ V = {z | z ∈ V ∧ realCoord j z = φ (otherRealCoords j z)})
    (q : Fin n → ℂ) (hq : q ∈ V) :
    IsLocalDefiningFunction M q V (fun z => φ (otherRealCoords j z) - realCoord j z) := by
  have hfun : (fun z => φ (otherRealCoords j z) - realCoord j z) =
      fun z => φ (ocL j z) - rcL j z := by
    ext z; rw [ocL_apply, rcL_apply]
  refine ⟨hV, hq, ?_, ?_, ?_⟩
  · rw [hfun]
    have h1 : ContDiffOn ℝ ∞ φ W := hφ.2.contDiffOn hφ.1.uniqueDiffOn
    refine ContDiffOn.sub ?_ (rcL j).contDiff.contDiffOn
    exact h1.comp (ocL j).contDiff.contDiffOn (fun z hz => by rw [ocL_apply]; exact hVW z hz)
  · intro x hx
    rw [hfun]
    have hφd : DifferentiableAt ℝ φ (ocL j x) := by
      rw [ocL_apply]; exact (hφ.2 _ (hVW x hx)).differentiableAt
    have hD : HasFDerivAt (fun z => φ (ocL j z) - rcL j z)
        (fderiv ℝ φ (ocL j x) ∘L ocL j - rcL j) x :=
      (hφd.hasFDerivAt.comp x (ocL j).hasFDerivAt).sub (rcL j).hasFDerivAt
    rw [hD.fderiv]
    intro h0
    set dir : Fin n → ℂ := Pi.single j.1 (if j.2 then Complex.I else 1)
    have h1 : ocL j dir = 0 := by
      ext ⟨⟨l, b⟩, hi⟩
      rw [ocL_apply]
      simp only [otherRealCoords, realCoord, Pi.zero_apply, dir]
      by_cases hl : l = j.1
      · subst hl
        have hb : b ≠ j.2 := fun e => hi (Prod.ext rfl e)
        obtain ⟨k, b'⟩ := j
        cases b <;> cases b' <;> simp_all
      · cases b <;> simp [hl]
    have h2 : rcL j dir = 1 := by
      rw [rcL_apply]; obtain ⟨k, b⟩ := j; cases b <;> simp [realCoord, dir]
    have := congrArg (fun L => L dir) h0
    simp [h1, h2] at this
  · rw [hMV]; ext z; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- derivatives of the complexification of a real-valued function are real in real directions. -/
lemma fderiv_real {I : Type} [Fintype I] (φc : (I → ℂ) → ℂ) (φ : (I → ℝ) → ℝ)
    (Vφ : Set (I → ℂ)) (hVφ : IsOpen Vφ) (x₀ : I → ℝ) (hx₀ : cre x₀ ∈ Vφ)
    (hd : DifferentiableAt ℂ φc (cre x₀)) (hR : ∀ x, cre x ∈ Vφ → φc (cre x) = φ x)
    (v : I → ℝ) : (fderiv ℂ φc (cre x₀) (cre v)).im = 0 := by
  let γ : ℝ → (I → ℂ) := fun t => cre x₀ + (t : ℂ) • cre v
  have hγ : HasDerivAt γ (cre v) 0 := by
    have H := (((hasDerivAt_id (0:ℝ)).ofReal_comp).smul_const (cre v)).const_add (cre x₀)
    simp only [id, Complex.ofReal_one, one_smul] at H
    exact H
  have hγ0 : γ 0 = cre x₀ := by simp [γ]
  have hcomp : HasDerivAt (φc ∘ γ) (fderiv ℂ φc (cre x₀) (cre v)) 0 := by
    have h := hd.hasFDerivAt.restrictScalars ℝ
    exact h.comp_hasDerivAt_of_eq (0:ℝ) hγ hγ0.symm
  have him : HasDerivAt (fun t => (φc (γ t)).im) (fderiv ℂ φc (cre x₀) (cre v)).im 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hcomp)
  have hev : (fun t => (φc (γ t)).im) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    have hγc : ContinuousAt γ 0 := hγ.continuousAt
    have : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ Vφ := hγc.preimage_mem_nhds (by rw [hγ0]; exact hVφ.mem_nhds hx₀)
    filter_upwards [this] with t ht
    have e : γ t = cre (x₀ + t • v) := cre_add_smul x₀ v t
    rw [e] at ht ⊢
    rw [hR _ ht]; simp
  have h0 : HasDerivAt (fun t => (φc (γ t)).im) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hev
  exact him.unique h0

/-- the key derivative of `Psi` does not vanish. -/
lemma Psi_deriv_ne (j : Fin n × Bool) (φc : (Idx j → ℂ) → ℂ) (ξ₀ : Idx j → ℂ)
    (hd : DifferentiableAt ℂ φc ξ₀)
    (hreal : (fderiv ℂ φc ξ₀ (Pi.single (sstar j) 1)).im = 0) :
    fderiv ℂ (Psi j φc) ξ₀ (Pi.single (sstar j) 1) ≠ 0 := by
  have hD : HasFDerivAt (Psi j φc)
      (((ContinuousLinearMap.proj j.1 : (Fin n → ℂ) →L[ℂ] ℂ) ∘L Zc) ∘L
        yhatD j (fderiv ℂ φc ξ₀)) ξ₀ :=
    (((ContinuousLinearMap.proj j.1 : (Fin n → ℂ) →L[ℂ] ℂ) ∘L Zc).hasFDerivAt).comp ξ₀
      (yhat_hasFDerivAt j φc ξ₀ hd)
  rw [hD.fderiv]
  set c := fderiv ℂ φc ξ₀ (Pi.single (sstar j) 1) with hc
  obtain ⟨k, b⟩ := j
  cases b
  · have : (((ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ) ∘L Zc) ∘L
        yhatD (k, false) (fderiv ℂ φc ξ₀)) (Pi.single (sstar (k, false)) 1) = c + Complex.I := by
      simp [Zc_apply, yhatD, sstar, hc]
    rw [this]
    intro h
    have := congrArg Complex.im h
    simp [hreal] at this
  · have : (((ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ) ∘L Zc) ∘L
        yhatD (k, true) (fderiv ℂ φc ξ₀)) (Pi.single (sstar (k, true)) 1) = 1 + Complex.I * c := by
      simp [Zc_apply, yhatD, sstar, hc]
    rw [this]
    intro h
    have := congrArg Complex.re h
    simp [hreal] at this

end LeblSCV.CR.SeveriAux

open scoped Topology ContDiff

namespace LeblSCV.CR.SeveriAux

variable {n : ℕ}

/-- Transport of the tangential Cauchy–Riemann equations to the complexified hypersurface, at a
real point: derivatives of `G ∘ yhat` vanish on the kernel of the derivative of `Zc ∘ yhat`. -/
lemma cr_transfer {M : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ} (hCR : IsSmoothCRFunction M f)
    {j : Fin n × Bool} {V : Set (Fin n → ℂ)} {φ : (Idx j → ℝ) → ℝ}
    (hdef : ∀ q ∈ V, IsLocalDefiningFunction M q V
      (fun z => φ (otherRealCoords j z) - realCoord j z))
    (hMV : M ∩ V = {z | z ∈ V ∧ realCoord j z = φ (otherRealCoords j z)})
    {U₀ : Set (Fin n → ℂ)} {F₀ : (Fin n → ℂ) → ℂ} (hU₀ : IsOpen U₀)
    (hF₀s : ContDiffOn ℝ ∞ F₀ U₀) (hF₀f : ∀ q ∈ M ∩ U₀, F₀ q = f q)
    {φc : (Idx j → ℂ) → ℂ} {Vφ : Set (Idx j → ℂ)} (hVφ : IsOpen Vφ)
    (hφc : AnalyticOnNhd ℂ φc Vφ) (hφcR : ∀ x, cre x ∈ Vφ → φc (cre x) = φ x)
    {G : (Fin n × Bool → ℂ) → ℂ} {Vh : Set (Fin n × Bool → ℂ)} (hVh : IsOpen Vh)
    (hG : AnalyticOnNhd ℂ G Vh) (hGR : ∀ y, cre y ∈ Vh → G (cre y) = F₀ (fromRC y))
    (x : Idx j → ℝ) (hxφ : cre x ∈ Vφ) (hxG : cre (extR j φ x) ∈ Vh)
    (hqV : qOf j φ x ∈ V) (hqU : qOf j φ x ∈ U₀)
    (w : Idx j → ℂ) (hw : fderiv ℂ (fun ξ => Zc (yhat j φc ξ)) (cre x) w = 0) :
    fderiv ℂ (fun ξ => G (yhat j φc ξ)) (cre x) w = 0 := by
  set q := qOf j φ x with hq
  have hqM : q ∈ M := by
    have : q ∈ M ∩ V := by
      rw [hMV]; exact ⟨hqV, by rw [realCoord_qOf, otherRealCoords_qOf]⟩
    exact this.1
  have hy : yhat j φc (cre x) = reRC q := by
    rw [yhat_cre j φ φc x (hφcR x hxφ), reRC_qOf]
  have hφd : DifferentiableAt ℂ φc (cre x) := (hφc _ hxφ).differentiableAt
  have hyD := yhat_hasFDerivAt j φc (cre x) hφd
  set L := yhatD j (fderiv ℂ φc (cre x))
  set a := L w with ha
  -- holomorphic part of `a` vanishes
  have hZa : Zc a = 0 := by
    have h := (Zc.hasFDerivAt.comp (cre x) hyD).fderiv
    have h' : fderiv ℂ (fun ξ => Zc (yhat j φc ξ)) (cre x) w = Zc (L w) := by
      rw [show (fun ξ => Zc (yhat j φc ξ)) = Zc ∘ yhat j φc from rfl, h]; rfl
    rw [← h']; exact hw
  -- derivative of `G ∘ yhat`
  have hGd : DifferentiableAt ℂ G (reRC q) := by
    rw [← hy]; exact (hG _ (by rw [yhat_cre j φ φc x (hφcR x hxφ)]; exact hxG)).differentiableAt
  have hGy : fderiv ℂ (fun ξ => G (yhat j φc ξ)) (cre x) w = fderiv ℂ G (reRC q) a := by
    have hG' : HasFDerivAt G (fderiv ℂ G (yhat j φc (cre x))) (yhat j φc (cre x)) := by
      rw [hy]; exact hGd.hasFDerivAt
    rw [show (fun ξ => G (yhat j φc ξ)) = G ∘ yhat j φc from rfl, (hG'.comp (cre x) hyD).fderiv]
    rw [hy]; rfl
  -- derivative of the complexified defining function
  have hRd : DifferentiableAt ℂ (Rhat j φc) (reRC q) := by
    have h1 : DifferentiableAt ℂ φc (restr j (reRC q)) := by
      rw [← hy, restr_yhat]; exact hφd
    exact (h1.comp _ (restr j).differentiableAt).sub
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n × Bool => ℂ) j).differentiableAt)
  have hRa : fderiv ℂ (Rhat j φc) (reRC q) a = 0 := by
    have hR' : HasFDerivAt (Rhat j φc) (fderiv ℂ (Rhat j φc) (yhat j φc (cre x)))
        (yhat j φc (cre x)) := by rw [hy]; exact hRd.hasFDerivAt
    have h1 := (hR'.comp (cre x) hyD).fderiv
    have h0 : (Rhat j φc ∘ yhat j φc) = fun _ => 0 := by
      ext ξ; exact Rhat_yhat j φc ξ
    rw [h0, fderiv_const_apply] at h1
    have := congrArg (fun T => T w) h1
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply] at this
    rw [hy] at this
    exact this.symm
  -- the two functions are given by their complexifications near `q`
  have hF₀eq : F₀ =ᶠ[𝓝 q] fun z => G (reRC z) := by
    have hopen : IsOpen {z : Fin n → ℂ | reRC z ∈ Vh} := hVh.preimage reRC.continuous
    have hmem : q ∈ {z : Fin n → ℂ | reRC z ∈ Vh} := by
      show reRC q ∈ Vh
      rw [← hy, yhat_cre j φ φc x (hφcR x hxφ)]; exact hxG
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [reRC_eq_cre] at hz ⊢
    rw [hGR _ hz, fromRC_rc]
  have hρeq : (fun z => ((φ (otherRealCoords j z) - realCoord j z : ℝ) : ℂ)) =ᶠ[𝓝 q]
      fun z => Rhat j φc (reRC z) := by
    have hopen : IsOpen {z : Fin n → ℂ | restr j (reRC z) ∈ Vφ} :=
      hVφ.preimage ((restr j).continuous.comp (reRC.continuous))
    have hmem : q ∈ {z : Fin n → ℂ | restr j (reRC z) ∈ Vφ} := by
      show restr j (reRC q) ∈ Vφ
      rw [← hy, restr_yhat]; exact hxφ
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [restr_reRC] at hz
    simp only [Rhat, restr_reRC, hφcR _ hz, reRC_apply]
    push_cast; ring
  -- apply the CR condition
  have hmem : Zsc a ∈ antiholTangent (fun z => φ (otherRealCoords j z) - realCoord j z) q := by
    show ∑ k, Zsc a k * wirtingerZbar
      (fun z => ((φ (otherRealCoords j z) - realCoord j z : ℝ) : ℂ)) k q = 0
    rw [wirtinger_of_cx (Rhat j φc) _ q hRd hρeq a hZa]
    exact hRa
  have hcr := hCR.2.2 q hqM V _ (hdef q hqV) U₀ F₀ hU₀ hqU hF₀s hF₀f (Zsc a) hmem
  rw [wirtinger_of_cx G F₀ q hGd hF₀eq a hZa] at hcr
  rw [hGy]; exact hcr

end LeblSCV.CR.SeveriAux

open scoped Topology ContDiff

namespace LeblSCV.CR.SeveriAux

theorem severi_main {n : ℕ} (M : Set (Fin n → ℂ)) (hM : IsRealAnalyticHypersurface M)
    (p : Fin n → ℂ) (hp : p ∈ M) (f : (Fin n → ℂ) → ℂ) (hf : IsRealAnalyticCRFunction M f) :
    ∃ (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ), IsOpen U ∧ p ∈ U ∧
      DifferentiableOn ℂ F U ∧ ∀ q ∈ M ∩ U, F q = f q := by
  classical
  obtain ⟨j, V, W, φ, hV, hpV, hφ, hVW, hMV⟩ := hM p hp
  obtain ⟨U₀, F₀, hpU₀, hF₀, hF₀f⟩ := hf.1 p hp
  have hCR := hf.2
  have hdef := fun q hq => isLocalDef (M := M) hV hφ hVW hMV q hq
  have hF₀s : ContDiffOn ℝ ∞ F₀ U₀ := hF₀.2.contDiffOn hF₀.1.uniqueDiffOn
  -- base points
  set x₀ : Idx j → ℝ := otherRealCoords j p with hx₀
  have hpφ : realCoord j p = φ x₀ := by
    have : p ∈ M ∩ V := ⟨hp, hpV⟩
    rw [hMV] at this; exact this.2
  have hqx₀ : qOf j φ x₀ = p := qOf_otherRealCoords j φ p hpφ
  -- complexify `φ`
  have hφa : AnalyticAt ℝ (fun x => (φ x : ℂ)) x₀ :=
    (Complex.ofRealCLM.analyticAt _).comp (hφ.2 x₀ (hVW p hpV))
  obtain ⟨Vφ, φc, hVφo, -, hx₀Vφ, hφc, hφcR'⟩ := LeblSCV.CR.complexification_local _ x₀ hφa
  have hφcR : ∀ x, cre x ∈ Vφ → φc (cre x) = φ x := fun x hx => hφcR' x hx
  -- complexify `F₀`
  set y₀ : Fin n × Bool → ℝ := fun i => realCoord i p with hy₀
  have hF₀a : AnalyticAt ℝ (fun y => F₀ (fromRC y)) y₀ := by
    have : AnalyticAt ℝ F₀ (fromRC y₀) := by rw [hy₀, fromRC_rc]; exact hF₀.2 p hpU₀
    exact this.comp (fromRC.analyticAt y₀)
  obtain ⟨Vh, G, hVho, -, hy₀Vh, hG, hGR'⟩ := LeblSCV.CR.complexification_local _ y₀ hF₀a
  have hGR : ∀ y, cre y ∈ Vh → G (cre y) = F₀ (fromRC y) := fun y hy => hGR' y hy
  set ξ₀ : Idx j → ℂ := cre x₀ with hξ₀
  have hextx₀ : extR j φ x₀ = y₀ := by
    ext i
    have := realCoord_fromRC (extR j φ x₀) i
    rw [← qOf, hqx₀] at this
    exact this.symm
  have hyξ₀ : yhat j φc ξ₀ = cre y₀ := by
    rw [yhat_cre j φ φc x₀ (hφcR x₀ hx₀Vφ), hextx₀]
  -- the open set `O` where everything is holomorphic
  have hyc : ContinuousOn (yhat j φc) Vφ := fun ξ hξ =>
    (yhat_analyticAt j φc ξ (hφc ξ hξ)).continuousAt.continuousWithinAt
  set O : Set (Idx j → ℂ) := Vφ ∩ yhat j φc ⁻¹' Vh with hO
  have hOo : IsOpen O := hyc.isOpen_inter_preimage hVφo hVho
  have hOφ : O ⊆ Vφ := Set.inter_subset_left
  have hξ₀O : ξ₀ ∈ O := ⟨hx₀Vφ, by show yhat j φc ξ₀ ∈ Vh; rw [hyξ₀]; exact hy₀Vh⟩
  have hPsia : ∀ ξ ∈ Vφ, AnalyticAt ℂ (Psi j φc) ξ := fun ξ hξ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j.1) ∘L Zc).analyticAt _
      |>.comp (yhat_analyticAt j φc ξ (hφc ξ hξ))
  have hPa : ∀ ξ ∈ Vφ, AnalyticAt ℂ (Pmap j φc) ξ := by
    intro ξ hξ
    have h1 : AnalyticAt ℂ (fun ξ : Idx j → ℂ => (ξ, Psi j φc ξ)) ξ :=
      analyticAt_id.prod (hPsia ξ hξ)
    have := AnalyticAt.comp (g := updL (sstar j)) ((updL (sstar j)).analyticAt _) h1
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [updL_apply, Pmap]
  have hPc : ContinuousOn (Pmap j φc) Vφ := fun ξ hξ => (hPa ξ hξ).continuousAt.continuousWithinAt
  have hGca : ∀ ξ ∈ O, AnalyticAt ℂ (fun ξ => G (yhat j φc ξ)) ξ := fun ξ hξ =>
    (hG _ hξ.2).comp (yhat_analyticAt j φc ξ (hφc ξ hξ.1))
  have hπa : ∀ ξ ∈ Vφ, AnalyticAt ℂ (fun ξ => Zc (yhat j φc ξ)) ξ := fun ξ hξ =>
    (Zc.analyticAt _).comp (yhat_analyticAt j φc ξ (hφc ξ hξ))
  -- implicit function
  have hc : fderiv ℂ (Psi j φc) ξ₀ (Pi.single (sstar j) 1) ≠ 0 := by
    apply Psi_deriv_ne j φc ξ₀ (hφc ξ₀ hx₀Vφ).differentiableAt
    have h := fderiv_real φc φ Vφ hVφo x₀ hx₀Vφ (hφc ξ₀ hx₀Vφ).differentiableAt hφcR
      (Pi.single (sstar j) 1)
    have e : cre (Pi.single (sstar j) (1:ℝ) : Idx j → ℝ) = Pi.single (sstar j) (1:ℂ) := by
      ext i; by_cases hi : i = sstar j
      · subst hi; simp [cre]
      · simp [cre, hi]
    rw [e] at h; exact h
  obtain ⟨Q, D₀, hD₀o, hPD₀, hQa, hQP₀, hPQ, hQP⟩ :=
    ift_package (sstar j) (Psi j φc) ξ₀ (hPsia ξ₀ hx₀Vφ) hc
  have hPQ' : ∀ ζ ∈ D₀, Pmap j φc (Q ζ) = ζ := hPQ
  set ζ₀ := Pmap j φc ξ₀ with hζ₀
  have hζ₀D₀ : ζ₀ ∈ D₀ := hPD₀
  have hQζ₀ : Q ζ₀ = ξ₀ := hQP₀
  have hQc : ContinuousOn Q D₀ := hQa.continuousOn
  set D := D₀ ∩ Q ⁻¹' O with hD
  have hDo : IsOpen D := hQc.isOpen_inter_preimage hD₀o hOo
  have hζ₀D : ζ₀ ∈ D := ⟨hζ₀D₀, by show Q ζ₀ ∈ O; rw [hQζ₀]; exact hξ₀O⟩
  set K : (Idx j → ℂ) → ℂ := fun ζ => G (yhat j φc (Q ζ)) with hK
  have hKa : AnalyticOnNhd ℂ K D := fun ζ hζ => (hGca _ hζ.2).comp (hQa ζ hζ.1)
  obtain ⟨E, hEp, hEo, hξ₀E⟩ := eventually_nhds_iff.mp hQP
  have hEp' : ∀ ξ ∈ E, Q (Pmap j φc ξ) = ξ := hEp
  -- the neighbourhood `N` of `ξ₀`
  set Ncx := (O ∩ Pmap j φc ⁻¹' D) ∩ E with hNcx
  have hNcxo : IsOpen Ncx :=
    ((hPc.mono hOφ).isOpen_inter_preimage hOo hDo).inter hEo
  have hξ₀Ncx : ξ₀ ∈ Ncx := ⟨⟨hξ₀O, hζ₀D⟩, hξ₀E⟩
  have hqc : ContinuousAt (qOf j φ) x₀ := by
    have hφc0 : ContinuousAt φ x₀ := (hφ.2 x₀ (hVW p hpV)).continuousAt
    have : ContinuousAt (extR j φ) x₀ := by
      refine continuousAt_pi.mpr (fun i => ?_)
      by_cases h : i = j
      · subst h; simpa [extR] using hφc0
      · simpa [extR, h] using (continuous_apply (⟨i, h⟩ : Idx j)).continuousAt
    exact fromRC.continuous.continuousAt.comp this
  have hreal : ∀ᶠ x in 𝓝 x₀, qOf j φ x ∈ V ∩ U₀ :=
    hqc.preimage_mem_nhds (by rw [hqx₀]; exact (hV.inter hF₀.1).mem_nhds ⟨hpV, hpU₀⟩)
  obtain ⟨r₁, hr₁, hr₁p⟩ := Metric.eventually_nhds_iff.mp hreal
  obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.isOpen_iff.mp hNcxo ξ₀ hξ₀Ncx
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  set N := Metric.ball ξ₀ r with hN
  have hNsub : N ⊆ Ncx := (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂s
  have hNreal : ∀ x : Idx j → ℝ, cre x ∈ N → qOf j φ x ∈ V ∩ U₀ := by
    intro x hx
    apply hr₁p
    rw [Metric.mem_ball, hξ₀, dist_cre] at hx
    exact lt_of_lt_of_le hx (min_le_left _ _)
  -- vanishing of the derivatives of `K` along the fibres of `Zp`
  have hkey : ∀ d, Zp j d = 0 → ∀ ξ ∈ N, fderiv ℂ K (Pmap j φc ξ) d = 0 := by
    intro d hd
    refine eq_zero_of_real N Metric.isOpen_ball (Metric.isConnected_ball hr0)
      (fun ξ => fderiv ℂ K (Pmap j φc ξ) d) ?_ x₀ (Metric.mem_ball_self hr0) ?_
    · intro ξ hξ
      have hξ' := hNsub hξ
      have h1 : AnalyticAt ℂ (fderiv ℂ K) (Pmap j φc ξ) := hKa.fderiv _ hξ'.1.2
      have h2 := h1.comp (hPa ξ (hOφ hξ'.1.1))
      exact (h2.differentiableAt.clm_apply (differentiableAt_const d)).differentiableWithinAt
    · intro x hx
      have hx' := hNsub hx
      set ξ := cre x with hξ
      have hξO : ξ ∈ O := hx'.1.1
      have hPξD : Pmap j φc ξ ∈ D := hx'.1.2
      have hQPξ : Q (Pmap j φc ξ) = ξ := hEp' ξ hx'.2
      have hQd : DifferentiableAt ℂ Q (Pmap j φc ξ) := (hQa _ hPξD.1).differentiableAt
      have hGcd : HasFDerivAt (fun ξ => G (yhat j φc ξ))
          (fderiv ℂ (fun ξ => G (yhat j φc ξ)) (Q (Pmap j φc ξ))) (Q (Pmap j φc ξ)) := by
        rw [hQPξ]; exact (hGca ξ hξO).differentiableAt.hasFDerivAt
      have hKd : fderiv ℂ K (Pmap j φc ξ) =
          fderiv ℂ (fun ξ => G (yhat j φc ξ)) ξ ∘L fderiv ℂ Q (Pmap j φc ξ) := by
        have := (hGcd.comp (Pmap j φc ξ) hQd.hasFDerivAt).fderiv
        rw [hQPξ] at this
        exact this
      set w := fderiv ℂ Q (Pmap j φc ξ) d with hw
      have hπd : HasFDerivAt (fun ξ => Zc (yhat j φc ξ))
          (fderiv ℂ (fun ξ => Zc (yhat j φc ξ)) (Q (Pmap j φc ξ))) (Q (Pmap j φc ξ)) := by
        rw [hQPξ]; exact (hπa ξ (hOφ hξO)).differentiableAt.hasFDerivAt
      have hπQ : (fun ζ => Zc (yhat j φc (Q ζ))) =ᶠ[𝓝 (Pmap j φc ξ)] Zp j := by
        filter_upwards [hD₀o.mem_nhds hPξD.1] with ζ hζ
        rw [← Zp_Pmap, hPQ' ζ hζ]
      have hπw : fderiv ℂ (fun ξ => Zc (yhat j φc ξ)) ξ w = 0 := by
        have h1 := (hπd.comp (Pmap j φc ξ) hQd.hasFDerivAt).fderiv
        rw [hQPξ] at h1
        have h2 : fderiv ℂ (fun ζ => Zc (yhat j φc (Q ζ))) (Pmap j φc ξ) = Zp j := by
          rw [hπQ.fderiv_eq]; exact (Zp j).fderiv
        have h3 : fderiv ℂ ((fun ξ => Zc (yhat j φc ξ)) ∘ Q) (Pmap j φc ξ) = Zp j := h2
        rw [h1] at h3
        have := congrArg (fun T => T d) h3
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at this
        rw [hw, this, hd]
      have hxφ : cre x ∈ Vφ := hOφ hξO
      have hxG : cre (extR j φ x) ∈ Vh := by
        have := hξO.2
        simp only [Set.mem_preimage] at this
        rwa [yhat_cre j φ φc x (hφcR x hxφ)] at this
      have hq := hNreal x hx
      have := cr_transfer hCR hdef hMV hF₀.1 hF₀s hF₀f hVφo hφc hφcR hVho hG hGR x hxφ hxG
        hq.1 hq.2 w hπw
      show fderiv ℂ K (Pmap j φc ξ) d = 0
      rw [hKd]
      exact this
  -- the ball `B` around `ζ₀`
  have hQcD : ContinuousOn Q D := hQc.mono Set.inter_subset_left
  obtain ⟨r', hr', hB⟩ := Metric.isOpen_iff.mp
    (hQcD.isOpen_inter_preimage hDo Metric.isOpen_ball) ζ₀
    ⟨hζ₀D, by show Q ζ₀ ∈ N; rw [hQζ₀]; exact Metric.mem_ball_self hr0⟩
  set B := Metric.ball ζ₀ r' with hBdef
  have hBD : B ⊆ D := fun ζ hζ => (hB hζ).1
  have hBN : ∀ ζ ∈ B, Q ζ ∈ N := fun ζ hζ => (hB hζ).2
  have hKB : ∀ d, Zp j d = 0 → ∀ ζ ∈ B, fderiv ℂ K ζ d = 0 := by
    intro d hd ζ hζ
    have := hkey d hd (Q ζ) (hBN ζ hζ)
    rwa [hPQ' ζ (hBD hζ).1] at this
  have hconst : ∀ ζ₁ ∈ B, ∀ ζ₂ ∈ B, Zp j ζ₁ = Zp j ζ₂ → K ζ₁ = K ζ₂ := by
    intro ζ₁ h₁ ζ₂ h₂ he
    exact const_of_fderiv_dir K B Metric.isOpen_ball (convex_ball _ _)
      (hKa.differentiableOn.mono hBD) ζ₁ ζ₂ h₁ h₂
      (fun ζ hζ => hKB _ (by rw [map_sub, he, sub_self]) ζ hζ)
  -- the holomorphic extension
  set ι : (Fin n → ℂ) → (Idx j → ℂ) := fun z => ζ₀ + iota0 j (z - p) with hι
  have hιc : Continuous ι := continuous_const.add ((iota0 j).continuous.comp (continuous_id.sub continuous_const))
  have hZpζ₀ : Zp j ζ₀ = p := by
    rw [hζ₀, Zp_Pmap, hyξ₀, Zc_cre, hy₀, fromRC_rc]
  have hZpι : ∀ z, Zp j (ι z) = z := by
    intro z; simp only [hι, map_add, Zp_iota0, hZpζ₀]; abel
  have hcreoc : Continuous (fun z : Fin n → ℂ => cre (otherRealCoords j z)) := by
    have : (fun z : Fin n → ℂ => cre (otherRealCoords j z)) = fun z => restr j (reRC z) := by
      ext z; rw [restr_reRC]
    rw [this]; exact (restr j).continuous.comp reRC.continuous
  have hNB : IsOpen (N ∩ Pmap j φc ⁻¹' B) :=
    (hPc.mono (fun ξ hξ => hOφ (hNsub hξ).1.1)).isOpen_inter_preimage Metric.isOpen_ball
      Metric.isOpen_ball
  set U := ((ι ⁻¹' B ∩ V) ∩ U₀) ∩ (fun z => cre (otherRealCoords j z)) ⁻¹' (N ∩ Pmap j φc ⁻¹' B)
    with hU
  have hUo : IsOpen U :=
    (((Metric.isOpen_ball.preimage hιc).inter hV).inter hF₀.1).inter (hNB.preimage hcreoc)
  have hpU : p ∈ U := by
    refine ⟨⟨⟨?_, hpV⟩, hpU₀⟩, ?_, ?_⟩
    · show ι p ∈ B; simp [hι, hBdef, hr']
    · show cre (otherRealCoords j p) ∈ N; rw [← hx₀]; exact Metric.mem_ball_self hr0
    · show Pmap j φc (cre (otherRealCoords j p)) ∈ B
      rw [← hx₀]; exact Metric.mem_ball_self hr'
  refine ⟨U, fun z => K (ι z), hUo, hpU, ?_, ?_⟩
  · intro z hz
    have h1 : DifferentiableAt ℂ K (ι z) := (hKa _ (hBD hz.1.1.1)).differentiableAt
    have h2 : DifferentiableAt ℂ ι z :=
      (differentiableAt_const _).add ((iota0 j).differentiableAt.comp z
        (differentiableAt_id.sub (differentiableAt_const _)))
    exact (h1.comp z h2).differentiableWithinAt
  · rintro q ⟨hqM, hqU⟩
    set x := otherRealCoords j q with hxq
    have hqrel : realCoord j q = φ x := by
      have : q ∈ M ∩ V := ⟨hqM, hqU.1.1.2⟩
      rw [hMV] at this; exact this.2
    have hqq : qOf j φ x = q := qOf_otherRealCoords j φ q hqrel
    have hξN : cre x ∈ N := hqU.2.1
    have hPξB : Pmap j φc (cre x) ∈ B := hqU.2.2
    have hξO : cre x ∈ O := (hNsub hξN).1.1
    have hyξ : yhat j φc (cre x) = cre (extR j φ x) := yhat_cre j φ φc x (hφcR x (hOφ hξO))
    have hGξ : G (yhat j φc (cre x)) = f q := by
      have hmem : cre (extR j φ x) ∈ Vh := by
        have := hξO.2; simp only [Set.mem_preimage] at this; rwa [hyξ] at this
      rw [hyξ, hGR _ hmem, ← qOf, hqq]
      exact hF₀f q ⟨hqM, hqU.1.2⟩
    have hKP : K (Pmap j φc (cre x)) = f q := by
      simp only [hK, hEp' _ (hNsub hξN).2, hGξ]
    have hZ : Zp j (Pmap j φc (cre x)) = q := by
      rw [Zp_Pmap, hyξ, Zc_cre, ← qOf, hqq]
    show K (ι q) = f q
    rw [hconst (ι q) hqU.1.1.1 _ hPξB (by rw [hZpι, hZ]), hKP]

end LeblSCV.CR.SeveriAux

open LeblSCV.CR in
theorem solution {n : ℕ} (M : Set (Fin n → ℂ)) (hM : IsRealAnalyticHypersurface M)
    (p : Fin n → ℂ) (hp : p ∈ M) (f : (Fin n → ℂ) → ℂ) (hf : IsRealAnalyticCRFunction M f) :
    ∃ (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → ℂ), IsOpen U ∧ p ∈ U ∧
      DifferentiableOn ℂ F U ∧ ∀ q ∈ M ∩ U, F q = f q :=
  LeblSCV.CR.SeveriAux.severi_main M hM p hp f hf
