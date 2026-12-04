-- Prove2me | solution 1 for BirkhoffGlobalSection.geometric_retrograde_leviCivita_transverse_hopf
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-04T17:39:38.642483+00:00
-- url     : https://prove2.me/submissions/42f16410-99b9-4301-8b8d-0eaff23e6246
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_9e.hex_fb.Def_BirkhoffGlobalSection_TransverseHopf
import Theorems.hex_e0.hex_c0.Thm_BirkhoffGlobalSection_left_energy_component_geometry
import Theorems.hex_6e.hex_65.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Theorems.hex_9b.hex_b9.Thm_BirkhoffGlobalSection_leftComponent_transverse_zgraph_loop_hopf
import Mathlib

open BirkhoffGlobalSection Set
open scoped ContDiff

namespace RegHopf

noncomputable section

/-! ### Algebra -/

def dot4 (a b : Phase) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

lemma vec_expand (w : Phase) :
    w = w 0 • coordinateVector 0 + w 1 • coordinateVector 1 + w 2 • coordinateVector 2
      + w 3 • coordinateVector 3 := by
  ext i; fin_cases i <;> simp [coordinateVector]

lemma fderiv_dot (F : Phase → ℝ) (p w : Phase) :
    fderiv ℝ F p w = dot4 (fun i => partialDerivative F p i) w := by
  conv_lhs => rw [vec_expand w]
  simp [map_add, map_smul, dot4, partialDerivative]; ring

/-- The radial contact form evaluated on the Hamiltonian field is half the radial derivative. -/
lemma contact_hvf (F : Phase → ℝ) (y : Phase) :
    phaseRadialContact y (hamiltonianVectorField F y) = fderiv ℝ F y y / 2 := by
  rw [fderiv_dot]
  simp [phaseRadialContact, phaseSymplecticForm, hamiltonianVectorField, dot4]; ring

lemma hvf_smooth {F : Phase → ℝ} {p : Phase} (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (hamiltonianVectorField F) p := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) p := hF.fderiv_right (by simp)
  have h : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun p => fderiv ℝ F p (coordinateVector i)) p :=
    fun i => hd.clm_apply contDiffAt_const
  show ContDiffAt ℝ ∞ (fun p => ![fderiv ℝ F p (coordinateVector 2),
    fderiv ℝ F p (coordinateVector 3), -fderiv ℝ F p (coordinateVector 0),
    -fderiv ℝ F p (coordinateVector 1)]) p
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · simpa using h 2
  · simpa using h 3
  · simpa using (h 0).neg
  · simpa using (h 1).neg

/-! ### Square roots of plane points -/

def toC (u : Plane) : ℂ := ⟨u 0, u 1⟩

lemma toC_injective : Function.Injective toC := by
  intro u w h
  have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma toC_neg (u : Plane) : toC (-u) = -toC u := by
  apply Complex.ext <;> simp [toC]

/-- The relative position is twice the complex square of the `z`-coordinate. -/
lemma relPos_eq (μ : ℝ) (s : Phase) :
    toC (relativePosition μ s) = 2 * toC ![s 0, s 1] ^ 2 := by
  apply Complex.ext <;>
    simp [toC, relativePosition, leviCivitaPosition, pow_two] <;> ring

lemma relPos_neg (μ : ℝ) (s : Phase) : relativePosition μ (-s) = relativePosition μ s := by
  apply toC_injective; rw [relPos_eq, relPos_eq]
  have : toC ![(-s) 0, (-s) 1] = -toC ![s 0, s 1] := by apply Complex.ext <;> simp [toC]
  rw [this, neg_sq]

lemma natle (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (WithTop.coe_le_coe.2 (le_top : (n : ℕ∞) ≤ ⊤))

/-- A continuous function with values in `{1, -1}` on `ℝ` is constant. -/
lemma sign_const {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, f t = 1 ∨ f t = -1) (t : ℝ) :
    f t = f 0 := by
  by_contra hne
  have hy : (0:ℝ) ∈ uIcc (f 0) (f t) := by
    rcases h 0 with h0 | h0 <;> rcases h t with ht | ht <;> simp_all [Set.mem_uIcc] <;>
      norm_num
  obtain ⟨c', -, hc'⟩ := intermediate_value_uIcc hf.continuousOn hy
  rcases h c' with h1 | h1 <;> linarith

theorem reduction (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (δ : AntipodalPeriodicTrajectory φ) (hδ : IsGeometricBirkhoffRetrogradeTrajectory φ δ) :
    Nonempty (EquivariantTransverseHopfIsotopy
      (radialNormalize '' orbitSet (antipodalTrajectoryDoubleLift φ hanti δ))) := by
  obtain ⟨-, hKreg, -, -, -⟩ := left_energy_component_geometry μ c hμ0 hμ1 hc
  have hstar := left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc
  set p := δ.point
  set P := δ.period
  have hP := δ.period_pos
  set x : ℝ → Phase := fun t => ((φ t p : LeftEnergyState μ c) : Phase) with hx_def
  have hrange : orbitSet (antipodalTrajectoryDoubleLift φ hanti δ) = Set.range x := rfl
  rw [hrange]
  obtain ⟨hz, -, hrinj, hwind⟩ := hδ
  have hflow : ∀ s t, φ (s + t) p = φ s (φ t p) := fun s t => φ.map_add s t p
  have hφ0 : ∀ q, φ 0 q = q := fun q => φ.map_zero_apply q
  have hxmem : ∀ t, x t ∈ leftEnergyComponent μ c := fun t => (φ t p).2
  have hx0 : x 0 = (p : Phase) := by simp only [x, hφ0]
  set X := hamiltonianVectorField (leviCivitaHamiltonian μ c)
  -- derivative along the orbit
  have hder : ∀ t, HasDerivAt x (X (x t)) t := by
    intro t
    have h0 := hφ (φ t p)
    have h1 : HasDerivAt (fun s => ((φ s (φ t p) : LeftEnergyState μ c) : Phase)) (X (x t))
        (t - t) := by rw [sub_self]; exact h0
    have h2 := h1.comp_sub_const t t
    have he : (fun u => ((φ (u - t) (φ t p) : LeftEnergyState μ c) : Phase)) = x := by
      funext u; simp only [x]; rw [← hflow, sub_add_cancel]
    rwa [he] at h2
  -- smoothness
  have hXs : ∀ t, ContDiffAt ℝ ∞ X (x t) := fun t => hvf_smooth (hKreg _ (hxmem t)).1
  have hderiv_eq : deriv x = fun t => X (x t) := funext fun t => (hder t).deriv
  have hsmooth : ContDiff ℝ ∞ x := by
    rw [contDiff_infty]; intro n
    induction n with
    | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hder t).continuousAt)
    | succ n ih =>
      have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [e, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hder t).differentiableAt, fun h => absurd h (by simp), ?_⟩
      rw [hderiv_eq]
      exact contDiff_iff_contDiffAt.2 fun t =>
        ((hXs t).of_le (natle n)).comp t (ih.contDiffAt)
  -- transversality
  have htrans : ∀ t, 0 < phaseRadialContact (x t) (deriv x t) := by
    intro t; rw [hderiv_eq, contact_hvf]; have := hstar _ (hxmem t); linarith
  -- antipodal symmetry
  have hanti' : ∀ t, x (t + P) = -x t := by
    intro t
    simp only [x]; rw [hflow]
    exact hanti t p (φ P p) δ.antipodal_closed
  have hp0 : (p : Phase) ≠ 0 := by
    intro h; have := hz 0
    have e : ((φ 0 p : LeftEnergyState μ c) : Phase) = 0 := by rw [hφ0]; exact h
    rw [e] at this; simp [zNormSq] at this
  -- injectivity on two quotient periods
  have hret : ∀ a b, x a = x b → x (b - a) = (p : Phase) := by
    intro a b hab
    have hs : φ b p = φ a p := Subtype.ext hab.symm
    simp only [x]
    rw [show b - a = -a + b by ring, hflow, hs, ← hflow, neg_add_cancel, hφ0]
  have hinj : Set.InjOn x (Set.Ico 0 (2 * P)) := by
    have key : ∀ a b, a ∈ Set.Ico 0 (2 * P) → b ∈ Set.Ico 0 (2 * P) → a < b → x a ≠ x b := by
      intro a b ha hb hab heq
      have hd := hret a b heq
      set d := b - a
      have hd0 : 0 < d := by simp only [d]; linarith
      have hd2 : d < 2 * P := by simp only [d]; linarith [ha.1, hb.2]
      rcases lt_trichotomy d P with h | h | h
      · exact (δ.prime d hd0 h).1 hd
      · apply hp0
        have h1 : ((φ P p : LeftEnergyState μ c) : Phase) = (p : Phase) := by rw [← h]; exact hd
        have h2 := δ.antipodal_closed
        rw [h1] at h2
        have : (2:ℝ) • (p : Phase) = 0 := by
          rw [two_smul]
          calc (p : Phase) + p = -(p : Phase) + p := congrArg (· + (p : Phase)) h2
            _ = 0 := neg_add_cancel _
        exact (smul_eq_zero.1 this).resolve_left (by norm_num)
      · have h1 : x (d - P + P) = -x (d - P) := hanti' (d - P)
        rw [sub_add_cancel, hd] at h1
        have h2 : x (d - P) = -(p : Phase) := by rw [h1]; simp
        exact (δ.prime (d - P) (by linarith) (by linarith)).2 h2
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (key a b ha hb h)
    · exact h
    · exact absurd hab.symm (key b a hb ha h)
  -- the z-projection
  set zc : ℝ → Plane := fun t => ![x t 0, x t 1]
  have hrel_z : ∀ t, toC (relativePosition μ (x t)) = 2 * toC (zc t) ^ 2 := fun t =>
    relPos_eq μ (x t)
  have hzc_ne : ∀ t, zc t ≠ 0 := by
    intro t h
    have h0 : x t 0 = 0 := by simpa [zc] using congrFun h 0
    have h1 : x t 1 = 0 := by simpa [zc] using congrFun h 1
    have := hz t
    change 0 < x t 0 ^ 2 + x t 1 ^ 2 at this
    rw [h0, h1] at this; norm_num at this
  have hzneg : ∀ t, zc (t + P) = -zc t := by
    intro t; ext i; fin_cases i <;> simp [zc, hanti']
  have hrelP : ∀ t, relativePosition μ (x (t + P)) = relativePosition μ (x t) := by
    intro t; rw [hanti', relPos_neg]
  have hzinj : Set.InjOn zc (Set.Ico 0 (2 * P)) := by
    have hrz : ∀ a b, zc a = zc b → relativePosition μ (x a) = relativePosition μ (x b) := by
      intro a b h; apply toC_injective; rw [hrel_z, hrel_z, h]
    -- reduction to one quotient period
    have hred : ∀ a ∈ Set.Ico 0 (2 * P), ∃ a0 ∈ Set.Ico 0 P, ∃ ε : Bool,
        a = a0 + (if ε then P else 0) ∧ zc a = (if ε then -zc a0 else zc a0) := by
      intro a ha
      by_cases h : a < P
      · exact ⟨a, ⟨ha.1, h⟩, false, by simp, by simp⟩
      · refine ⟨a - P, ⟨by linarith, by linarith [ha.2]⟩, true, by simp, ?_⟩
        simp only [if_true]
        have := hzneg (a - P); rwa [sub_add_cancel] at this
    intro a ha b hb hab
    obtain ⟨a0, ha0, εa, rfl, hza⟩ := hred a ha
    obtain ⟨b0, hb0, εb, rfl, hzb⟩ := hred b hb
    have hrel0 : relativePosition μ (x a0) = relativePosition μ (x b0) := by
      have := hrz _ _ hab
      have hA : relativePosition μ (x (a0 + if εa then P else 0)) = relativePosition μ (x a0) := by
        cases εa <;> simp [hrelP]
      have hB : relativePosition μ (x (b0 + if εb then P else 0)) = relativePosition μ (x b0) := by
        cases εb <;> simp [hrelP]
      rwa [hA, hB] at this
    have hab0 : a0 = b0 := hrinj ha0 hb0 hrel0
    subst hab0
    cases εa <;> cases εb
    · rfl
    · exfalso
      simp only [Bool.false_eq_true, if_false, if_true, add_zero] at hab
      rw [hzneg] at hab
      apply hzc_ne a0
      have : (2:ℝ) • zc a0 = 0 := by
        rw [two_smul]
        calc zc a0 + zc a0 = -zc a0 + zc a0 := congrArg (· + zc a0) hab
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    · exfalso
      simp only [Bool.false_eq_true, if_false, if_true, add_zero] at hab
      rw [hzneg] at hab
      apply hzc_ne a0
      have : (2:ℝ) • zc a0 = 0 := by
        rw [two_smul]
        calc zc a0 + zc a0 = -zc a0 + zc a0 := congrArg (· + zc a0) hab.symm
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    · rfl
  -- winding of the z-projection
  have hzwind : HasPolarWinding zc (2 * P) 1 := by
    obtain ⟨ρ, θ, hρc, hθc, hρpos, hrep, hρper, hθper⟩ := hwind
    set w : ℝ → Plane := fun t =>
      ![Real.sqrt (ρ t / 2) * Real.cos (θ t / 2), Real.sqrt (ρ t / 2) * Real.sin (θ t / 2)]
    have hwsq : ∀ t, toC (relativePosition μ (x t)) = 2 * toC (w t) ^ 2 := by
      intro t
      rw [show relativePosition μ (x t) = ![ρ t * Real.cos (θ t), ρ t * Real.sin (θ t)] from
        hrep t]
      have hs : Real.sqrt (ρ t / 2) ^ 2 = ρ t / 2 := Real.sq_sqrt (by linarith [hρpos t])
      have hc2 : Real.cos (θ t) = Real.cos (θ t / 2) ^ 2 - Real.sin (θ t / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (θ t / 2)
        have h2 := Real.sin_sq_add_cos_sq (θ t / 2)
        rw [show 2 * (θ t / 2) = θ t by ring] at h1
        linarith
      have hs2 : Real.sin (θ t) = 2 * Real.sin (θ t / 2) * Real.cos (θ t / 2) := by
        rw [← Real.sin_two_mul]; ring_nf
      have hs' : Real.sqrt (ρ t) / Real.sqrt 2 * (Real.sqrt (ρ t) / Real.sqrt 2) = ρ t / 2 := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith [hρpos t]),
          Real.mul_self_sqrt (by norm_num)]
      apply Complex.ext
      · simp [toC, w, pow_two]
        linear_combination (ρ t) * hc2 -
          2 * (Real.cos (θ t / 2) ^ 2 - Real.sin (θ t / 2) ^ 2) * hs'
      · simp [toC, w, pow_two]
        linear_combination (ρ t) * hs2 - 4 * Real.sin (θ t / 2) * Real.cos (θ t / 2) * hs'
    have hpm : ∀ t, zc t = w t ∨ zc t = -w t := by
      intro t
      have h := (hrel_z t).symm.trans (hwsq t)
      have h' : toC (zc t) ^ 2 = toC (w t) ^ 2 := by
        have := mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0) h; exact this
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h1 | h1
      · exact Or.inl (toC_injective h1)
      · right; apply toC_injective; rw [h1, toC_neg]
    set sg : ℝ → ℝ := fun t => (zc t 0 * w t 0 + zc t 1 * w t 1) / (ρ t / 2)
    have hwn : ∀ t, w t 0 * w t 0 + w t 1 * w t 1 = ρ t / 2 := by
      intro t
      have hs : Real.sqrt (ρ t / 2) ^ 2 = ρ t / 2 := Real.sq_sqrt (by linarith [hρpos t])
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have := Real.sin_sq_add_cos_sq (θ t / 2)
      nlinarith [hs]
    have hsg : ∀ t, sg t = 1 ∨ sg t = -1 := by
      intro t
      have hρ2 : ρ t / 2 ≠ 0 := by linarith [hρpos t]
      rcases hpm t with h | h
      · left; simp only [sg]; rw [h, hwn, div_self hρ2]
      · right; simp only [sg]; rw [h]; simp only [Pi.neg_apply]
        rw [show -w t 0 * w t 0 + -w t 1 * w t 1 = -(w t 0 * w t 0 + w t 1 * w t 1) by ring,
          hwn, neg_div, div_self hρ2]
    have hwc : Continuous w := by
      have h1 : Continuous fun t => Real.sqrt (ρ t / 2) := (hρc.div_const 2).sqrt
      have h2 : Continuous fun t => θ t / 2 := hθc.div_const 2
      exact continuous_pi fun i => by fin_cases i <;> simp [w] <;> fun_prop
    have hzcc : Continuous zc := by
      have hxc : Continuous x := hsmooth.continuous
      exact continuous_pi fun i => by
        fin_cases i <;> simp [zc] <;> fun_prop
    have hsgc : Continuous sg := by
      have h0 : Continuous fun t => zc t 0 := (continuous_apply 0).comp hzcc
      have h1 : Continuous fun t => zc t 1 := (continuous_apply 1).comp hzcc
      have h2 : Continuous fun t => w t 0 := (continuous_apply 0).comp hwc
      have h3 : Continuous fun t => w t 1 := (continuous_apply 1).comp hwc
      exact ((h0.mul h2).add (h1.mul h3)).div (hρc.div_const 2) fun t => by linarith [hρpos t]
    have hsgconst : ∀ t, sg t = sg 0 := sign_const hsgc hsg
    have hzw : ∀ t, zc t = sg 0 • w t := by
      intro t
      rcases hpm t with h | h
      · have : sg t = 1 := by
          simp only [sg]; rw [h, hwn, div_self (by linarith [hρpos t])]
        rw [← hsgconst t, this, one_smul, h]
      · have : sg t = -1 := by
          simp only [sg]; rw [h]; simp only [Pi.neg_apply]
          rw [show -w t 0 * w t 0 + -w t 1 * w t 1 = -(w t 0 * w t 0 + w t 1 * w t 1) by ring,
            hwn, neg_div, div_self (by linarith [hρpos t])]
        rw [← hsgconst t, this, neg_one_smul, h]
    set κ : ℝ := if sg 0 = 1 then 0 else Real.pi
    refine ⟨fun t => Real.sqrt (ρ t / 2), fun t => θ t / 2 + κ, (hρc.div_const 2).sqrt,
      (hθc.div_const 2).add continuous_const, fun t => Real.sqrt_pos.2 (by linarith [hρpos t]),
      ?_, ?_, ?_⟩
    · intro t
      rw [hzw t]
      rcases hsg 0 with h | h
      · simp only [κ, h, if_true, add_zero, one_smul, w]
      · simp only [κ, h, show ((-1:ℝ) = 1) = False by norm_num, if_false]
        ext i; fin_cases i <;> simp [w, Real.cos_add_pi, Real.sin_add_pi]
    · intro t
      show Real.sqrt (ρ (t + 2 * P) / 2) = Real.sqrt (ρ t / 2)
      rw [show t + 2 * P = (t + P) + P by ring, hρper, hρper]
    · intro t
      show θ (t + 2 * P) / 2 + κ = θ t / 2 + κ + 2 * Real.pi * 1
      rw [show t + 2 * P = (t + P) + P by ring, hθper, hθper]; ring
  exact ⟨(leftComponent_transverse_zgraph_loop_hopf μ c hμ0 hμ1 hc x P hP hxmem hsmooth hanti'
    hinj htrans hzinj hzwind).some⟩

end

end RegHopf

open BirkhoffGlobalSection in
theorem solution
    (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (δ : AntipodalPeriodicTrajectory φ)
    (hδ : IsGeometricBirkhoffRetrogradeTrajectory φ δ) :
    Nonempty (EquivariantTransverseHopfIsotopy
      (radialNormalize '' orbitSet (antipodalTrajectoryDoubleLift φ hanti δ))) :=
  RegHopf.reduction μ c hμ0 hμ1 hc φ hφ hanti δ hδ
