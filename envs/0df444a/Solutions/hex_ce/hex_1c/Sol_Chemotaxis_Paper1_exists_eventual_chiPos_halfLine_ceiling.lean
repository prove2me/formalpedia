-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_eventual_chiPos_halfLine_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:24:13.13985+00:00
-- url     : https://prove2.me/submissions/a22374dc-93f6-45bf-a0ad-6f1bd62f42d7

import Definitions.hex_b9.hex_6c.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineRectangle
import Definitions.hex_fa.hex_bf.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineSuccessor
import Definitions.hex_1b.hex_cb.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineTargets
import Definitions.hex_65.hex_8f.Def_Chemotaxis_Paper1_WholeLineChiPosTargetCeilingNatural
import Mathlib
import Theorems.hex_07.hex_6f.Thm_Chemotaxis_Paper1_leftHalfLine_le_of_weighted_resolver_reaction_supersolution

set_option maxSynthPendingDepth 3

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem chiPosTargetCeiling_zero (Ahat D lam : ℝ) :
    chiPosTargetCeiling Ahat D lam 0 = D := by
  simp [chiPosTargetCeiling]
theorem chiPosTargetCeiling_hasDerivAt (Ahat D lam t : ℝ) :
    HasDerivAt (chiPosTargetCeiling Ahat D lam)
      (-lam * (chiPosTargetCeiling Ahat D lam t - Ahat)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hasDerivAt_const t Ahat).add (hexp.const_mul (D - Ahat)) using 1 <;> (try rfl)
  simp [chiPosTargetCeiling]; ring
theorem chiPosTargetCeiling_ge_target
    {Ahat D lam t : ℝ} (hAD : Ahat ≤ D) :
    Ahat ≤ chiPosTargetCeiling Ahat D lam t := by
  unfold chiPosTargetCeiling
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hAD) (Real.exp_nonneg _))
theorem chiPosTargetCeiling_le_start
    {Ahat D lam t : ℝ} (hAD : Ahat ≤ D)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    chiPosTargetCeiling Ahat D lam t ≤ D := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiPosTargetCeiling
  have hgap : 0 ≤ D - Ahat := sub_nonneg.mpr hAD
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]
theorem chiPosTargetCeiling_tendsto_target
    {Ahat D lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiPosTargetCeiling Ahat D lam) atTop (nhds Ahat) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstA : Tendsto (fun _t : ℝ => Ahat) atTop (nhds Ahat) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => D - Ahat) atTop (nhds (D - Ahat)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => Ahat + (D - Ahat) * Real.exp (-lam * t)) atTop (nhds Ahat)
  simpa using hconstA.add (hconstGap.mul hexp)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Upper-tail bound: for `R' ≤ x`, `∫_{y > R'... }`... we instead bound the
right tail `∫_{y ≥ R'} e^{-|x-y|}` for `x ≤ R'`.  Here `x ≤ y` so
`|x-y| = y-x`, and `e^{-(y-x)} = e^{x}·e^{-y}`. -/
theorem exp_neg_abs_sub_Ici_le {x R' : ℝ} (hxR' : x ≤ R') :
    ∫ y in Ici R', Real.exp (-|x - y|) ≤ Real.exp x * Real.exp (-R') := by
  have hsub : ∫ y in Ici R', Real.exp (-|x - y|)
            = ∫ y in Ici R', Real.exp x * Real.exp (-1 * y) := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro y hy
    have hyR' : R' ≤ y := hy
    have hxy : x ≤ y := le_trans hxR' hyR'
    change Real.exp (-|x - y|) = Real.exp x * Real.exp (-1 * y)
    have habs : |x - y| = y - x := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs, show -(y - x) = x + (-1) * y by ring, Real.exp_add]
  rw [hsub, integral_const_mul]
  have hIci : ∫ y in Ici R', Real.exp (-1 * y) = ∫ y in Ioi R', Real.exp (-1 * y) := by
    rw [← integral_Ici_eq_integral_Ioi]
  rw [hIci, integral_exp_mul_Ioi (a := -1) (by norm_num) R']
  rw [show (-Real.exp (-1 * R') / -1) = Real.exp (-R') by rw [neg_div_neg_eq, div_one]; ring_nf]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- A population floor on `(-∞, z₀]` gives an explicit lower bound for the
frozen elliptic resolver at points at least `R` to the left of `z₀`.

The factor tends to one as `R → ∞`; no population lower bound to the right of
`z₀` is assumed. -/
theorem frozenElliptic_lower_of_left_halfLine_floor
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ y, 0 ≤ u y)
    {a z₀ R x : ℝ} (ha : 0 ≤ a)
    (hfloor : ∀ y, y ≤ z₀ → a ≤ u y)
    (hR : 0 ≤ R) (hx : x ≤ z₀ - R) :
    (1 - Real.exp (-R) / 2) * a ^ p.γ ≤
      frozenElliptic p u x := by
  let K : ℝ → ℝ := fun y => Real.exp (-|x - y|)
  have hgamma0 : 0 ≤ p.γ := by linarith [p.hγ]
  have haPow0 : 0 ≤ a ^ p.γ := Real.rpow_nonneg ha p.γ
  have hxz₀ : x ≤ z₀ := by linarith
  have hKint : Integrable K := by
    simpa only [K] using exp_neg_abs_sub_integrable x
  have hsource : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  have hKsource : Integrable (fun y => K y * (u y) ^ p.γ) := by
    have hraw := Psi_kernel_integrable_of_isCUnifBdd
      (u := fun y => (u y) ^ p.γ) (l := 1) one_pos hsource x
    simpa only [K, Real.sqrt_one, neg_mul, one_mul] using hraw
  have htail0 := exp_neg_abs_sub_Ici_le (x := x) (R' := z₀) hxz₀
  have htailFactor : Real.exp x * Real.exp (-z₀) ≤ Real.exp (-R) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have htail :
      (∫ y in Set.Ici z₀, K y) ≤ Real.exp (-R) := by
    have htail0' :
        (∫ y in Set.Ici z₀, K y) ≤ Real.exp x * Real.exp (-z₀) := by
      simpa only [K] using htail0
    exact htail0'.trans htailFactor
  have hsplit := MeasureTheory.integral_add_compl
    (μ := volume) (s := Set.Iic z₀) measurableSet_Iic hKint
  have hmass : 2 - Real.exp (-R) ≤ ∫ y in Set.Iic z₀, K y := by
    rw [Set.compl_Iic, ← MeasureTheory.integral_Ici_eq_integral_Ioi,
      show (∫ y, K y) = 2 by
        simpa only [K] using exp_neg_abs_sub_integral_eq x] at hsplit
    linarith
  have hconstInt : Integrable (fun y => K y * a ^ p.γ) :=
    hKint.mul_const (a ^ p.γ)
  have hlocalMono :
      (∫ y in Set.Iic z₀, K y * a ^ p.γ) ≤
        ∫ y in Set.Iic z₀, K y * (u y) ^ p.γ := by
    exact MeasureTheory.setIntegral_mono_on
      hconstInt.integrableOn hKsource.integrableOn measurableSet_Iic
        (fun y hy => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ha (hfloor y hy) hgamma0)
          (Real.exp_nonneg _))
  have hlocalFull :
      (∫ y in Set.Iic z₀, K y * (u y) ^ p.γ) ≤
        ∫ y, K y * (u y) ^ p.γ := by
    exact MeasureTheory.integral_mono_measure
      MeasureTheory.Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun y =>
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hu_nonneg y) p.γ)))
      hKsource
  calc
    (1 - Real.exp (-R) / 2) * a ^ p.γ =
        (1 / 2) * ((2 - Real.exp (-R)) * a ^ p.γ) := by ring
    _ ≤ (1 / 2) * ((∫ y in Set.Iic z₀, K y) * a ^ p.γ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hmass haPow0) (by norm_num)
    _ = (1 / 2) * (∫ y in Set.Iic z₀, K y * a ^ p.γ) := by
      rw [MeasureTheory.integral_mul_const]
    _ ≤ (1 / 2) * (∫ y in Set.Iic z₀, K y * (u y) ^ p.γ) :=
      mul_le_mul_of_nonneg_left hlocalMono (by norm_num)
    _ ≤ (1 / 2) * (∫ y, K y * (u y) ^ p.γ) :=
      mul_le_mul_of_nonneg_left hlocalFull (by norm_num)
    _ = frozenElliptic p u x := by
      unfold frozenElliptic Psi
      dsimp only [K]
      simp only [Real.sqrt_one, neg_mul, one_mul]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- A weighted scalar ceiling stays above a positive-sensitivity solution on
a buffered left half-line.  The lower resolver estimate gives the exact
`a ^ m`-weighted tail budget. -/
theorem leftHalfLine_le_of_weighted_buffered_chiPos_ceiling
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T x₀ R c Lhat M G : ℝ} {q : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    (hT : 0 < T) (hR : 0 ≤ R)
    (hLhat : 0 ≤ Lhat) (hM : 0 ≤ M) (hLhatM : Lhat ≤ M) (hMG : M ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hconta : Continuous a)
    (hqglobal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (hqlocal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      x ≤ x₀ + R → q t x ∈ Set.Icc Lhat M)
    (harange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      a t ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, q 0 x ≤ a 0)
    (hbuffer : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ x ∈ Set.Icc x₀ (x₀ + R), q t x ≤ a t)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (htimea : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt a (deriv a t) t)
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x))
    (hpdea : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      a t * (1 - (a t) ^ p.α) +
          p.χ * (a t) ^ p.m * ((a t) ^ p.γ - Lhat ^ p.γ) +
          p.χ * (a t) ^ p.m * (Real.exp (-R) / 2) * Lhat ^ p.γ ≤
        deriv a t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, q t x ≤ a t := by
  have _ := hLhatM
  let tau : ℝ := Real.exp (-R) / 2
  let Dlo : ℝ := (1 - tau) * Lhat ^ p.γ
  refine leftHalfLine_le_of_weighted_resolver_reaction_supersolution
    p hchi_pos (T := T) (x₀ := x₀) (c := c) (M := M) (G := G)
      (Dlo := Dlo) (q := q) (a := a) hT hM hMG hcontq hconta hqglobal
      ?_ harange hinit ?_ htimeq hspace1q hspace2q htimea hpdeq ?_ ?_
  · intro t ht x hx
    have hxR : x ≤ x₀ + R := hx.trans (by linarith)
    have hlocal := hqlocal t ht x hxR
    exact ⟨hLhat.trans hlocal.1, hlocal.2⟩
  · intro t ht
    exact hbuffer t ht x₀ ⟨le_rfl, by linarith⟩
  · intro t x ht hx
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hsliceCont : Continuous (q t) :=
      hcontq.comp (continuous_const.prodMk continuous_id)
    have hsliceC : IsCUnifBdd (q t) := by
      refine ⟨hsliceCont, ⟨G, ?_⟩⟩
      intro y
      rw [abs_of_nonneg (hqglobal t htIcc y).1]
      exact (hqglobal t htIcc y).2
    dsimp [Dlo, tau]
    apply frozenElliptic_lower_of_left_halfLine_floor
      p hsliceC (fun y => (hqglobal t htIcc y).1) hLhat
      (fun y hy => (hqlocal t htIcc y hy).1) hR
    linarith
  · intro t ht
    have hbudget := hpdea ht
    rw [show a t * (1 - (a t) ^ p.α) = reactionFun p.α (a t) by rfl]
      at hbudget
    dsimp [Dlo, tau]
    nlinarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosCeilingGap_critical
    {p : CMParams} {ell x : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hx : 0 < x) :
    chiPosCeilingGap p ell x =
      (1 - p.χ) * x ^ p.α + p.χ * ell ^ p.γ * x ^ (p.m - 1) - 1 := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ = x ^ p.α := by
    rw [← Real.rpow_add hx]
    congr 1
    linarith
  unfold chiPosCeilingGap
  rw [mul_sub]
  rw [hpow]
  ring
theorem chiPosCeilingGap_strictMonoOn_Ioi
    {p : CMParams} {ell : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1) (hell : 0 ≤ ell) :
    StrictMonoOn (chiPosCeilingGap p ell) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hαpos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpowα : x ^ p.α < y ^ p.α :=
    Real.rpow_lt_rpow hx.le hxy hαpos
  have hpowm : x ^ (p.m - 1) ≤ y ^ (p.m - 1) :=
    Real.rpow_le_rpow hx.le hxy.le hm1
  have hlead :
      (1 - p.χ) * x ^ p.α < (1 - p.χ) * y ^ p.α :=
    mul_lt_mul_of_pos_left hpowα (sub_pos.mpr hχ1)
  have htail :
      p.χ * ell ^ p.γ * x ^ (p.m - 1) ≤
        p.χ * ell ^ p.γ * y ^ (p.m - 1) :=
    mul_le_mul_of_nonneg_left hpowm
      (mul_nonneg hχ0 (Real.rpow_nonneg hell _))
  rw [chiPosCeilingGap_critical hcritical hx,
    chiPosCeilingGap_critical hcritical hy]
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Algebraic fixed-point expansion of the paper wave operator at a positive
population value.  This is the exact nondivergence form consumed by the
buffered half-line comparison. -/
theorem paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos
    (p : CMParams) {c : ℝ} {q : ℝ → ℝ} {x : ℝ}
    (hqx : 0 < q x) :
    paperWaveOperator p c q q x =
      iteratedDeriv 2 q x + c * deriv q x -
        p.χ *
          (p.m * (q x) ^ (p.m - 1) * deriv q x *
              deriv (frozenElliptic p q) x +
            (q x) ^ p.m *
              (frozenElliptic p q x - (q x) ^ p.γ)) +
        reactionFun p.α (q x) := by
  have hpow_m : (q x) ^ p.m = q x * (q x) ^ (p.m - 1) := by
    calc
      (q x) ^ p.m = (q x) ^ (1 + (p.m - 1)) := by congr 1; ring
      _ = (q x) ^ (1 : ℝ) * (q x) ^ (p.m - 1) := by
        rw [Real.rpow_add hqx]
      _ = q x * (q x) ^ (p.m - 1) := by rw [Real.rpow_one]
  have hpow_tail :
      q x * (q x) ^ (p.m + p.γ - 1) =
        (q x) ^ p.m * (q x) ^ p.γ := by
    calc
      q x * (q x) ^ (p.m + p.γ - 1) =
          (q x) ^ (1 : ℝ) * (q x) ^ (p.m + p.γ - 1) := by
            rw [Real.rpow_one]
      _ = (q x) ^ ((1 : ℝ) + (p.m + p.γ - 1)) := by
            rw [← Real.rpow_add hqx]
      _ = (q x) ^ (p.m + p.γ) := by congr 1; ring
      _ = (q x) ^ p.m * (q x) ^ p.γ := by
            rw [Real.rpow_add hqx]
  unfold paperWaveOperator reactionFun
  dsimp only
  linear_combination
    p.χ * frozenElliptic p q x * hpow_m + p.χ * hpow_tail
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosHalfLineCeilingReserve_pos_of_tail_lt
    {p : CMParams} {ell A D tau : ℝ}
    (htail : p.χ * D ^ (p.m - 1) * tau * ell ^ p.γ <
      chiPosCeilingGap p ell A) :
    0 < chiPosHalfLineCeilingReserve p ell A D tau := by
  unfold chiPosHalfLineCeilingReserve
  linarith
theorem chiPosHalfLineCeilingRate_pos
    {p : CMParams} {ell A D tau : ℝ}
    (hA : 0 < A) (hAD : A < D)
    (hreserve : 0 < chiPosHalfLineCeilingReserve p ell A D tau) :
    0 < chiPosHalfLineCeilingRate p ell A D tau := by
  unfold chiPosHalfLineCeilingRate
  exact div_pos (mul_pos hA hreserve) (by linarith)
theorem chiPosHalfLineCeilingRate_mul_relaxation_le
    {p : CMParams} {ell A D tau : ℝ}
    (hA : 0 < A) (hAD : A < D)
    (hreserve : 0 < chiPosHalfLineCeilingReserve p ell A D tau) :
    chiPosHalfLineCeilingRate p ell A D tau * (D - A) ≤
      A * chiPosHalfLineCeilingReserve p ell A D tau := by
  have hden : 0 < D - A + 1 := by linarith
  have hfrac : (D - A) / (D - A + 1) ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  unfold chiPosHalfLineCeilingRate
  calc
    (A * chiPosHalfLineCeilingReserve p ell A D tau / (D - A + 1)) *
          (D - A) =
        (A * chiPosHalfLineCeilingReserve p ell A D tau) *
          ((D - A) / (D - A + 1)) := by ring
    _ ≤ (A * chiPosHalfLineCeilingReserve p ell A D tau) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_pos hA hreserve).le
    _ = A * chiPosHalfLineCeilingReserve p ell A D tau := mul_one _
/-- The target-capped ceiling pays both the local resolver-floor contribution
and the weighted tail `chi * a^m * tau * ell^gamma`.  The rate reserve uses
`D^(m-1)`, which controls every barrier value between `A` and `D`. -/
theorem chiPosTargetCeiling_tail_weighted_supersolution
    {p : CMParams} {ell A D tau t : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hchi0 : 0 ≤ p.χ) (hchi1 : p.χ < 1)
    (hell : 0 < ell) (_hell1 : ell ≤ 1)
    (h1A : 1 ≤ A) (hAD : A < D) (htau : 0 ≤ tau)
    (hreserve : 0 < chiPosHalfLineCeilingReserve p ell A D tau)
    (ht : 0 ≤ t) :
    reactionFun p.α
        (chiPosTargetCeiling A D
          (chiPosHalfLineCeilingRate p ell A D tau) t) +
        p.χ * (chiPosTargetCeiling A D
          (chiPosHalfLineCeilingRate p ell A D tau) t) ^ p.m *
          ((chiPosTargetCeiling A D
            (chiPosHalfLineCeilingRate p ell A D tau) t) ^ p.γ -
              ell ^ p.γ) +
        p.χ * (chiPosTargetCeiling A D
          (chiPosHalfLineCeilingRate p ell A D tau) t) ^ p.m *
          tau * ell ^ p.γ ≤
      deriv (chiPosTargetCeiling A D
        (chiPosHalfLineCeilingRate p ell A D tau)) t := by
  let lam : ℝ := chiPosHalfLineCeilingRate p ell A D tau
  let B : ℝ := chiPosTargetCeiling A D lam t
  have hApos : 0 < A := zero_lt_one.trans_le h1A
  have hDpos : 0 < D := hApos.trans hAD
  have hlam : 0 < lam :=
    chiPosHalfLineCeilingRate_pos hApos hAD hreserve
  have hBderiv : deriv (chiPosTargetCeiling A D lam) t =
      -lam * (B - A) := by
    simpa [B] using (chiPosTargetCeiling_hasDerivAt A D lam t).deriv
  have hBge : A ≤ B := chiPosTargetCeiling_ge_target hAD.le
  have hBle : B ≤ D := chiPosTargetCeiling_le_start hAD.le hlam.le ht
  have hBpos : 0 < B := hApos.trans_le hBge
  have hgapMono :
      chiPosCeilingGap p ell A ≤ chiPosCeilingGap p ell B := by
    by_cases hEq : A = B
    · simp [hEq]
    · exact (chiPosCeilingGap_strictMonoOn_Ioi hcritical hchi0 hchi1
        hell.le hApos hBpos (lt_of_le_of_ne hBge hEq)).le
  have hpowMono : B ^ (p.m - 1) ≤ D ^ (p.m - 1) :=
    Real.rpow_le_rpow hBpos.le hBle (sub_nonneg.mpr p.hm)
  have htailMono :
      p.χ * B ^ (p.m - 1) * tau * ell ^ p.γ ≤
        p.χ * D ^ (p.m - 1) * tau * ell ^ p.γ := by
    have hcoef : 0 ≤ p.χ * tau * ell ^ p.γ :=
      mul_nonneg (mul_nonneg hchi0 htau)
        (Real.rpow_nonneg hell.le _)
    calc
      p.χ * B ^ (p.m - 1) * tau * ell ^ p.γ =
          (p.χ * tau * ell ^ p.γ) * B ^ (p.m - 1) := by ring
      _ ≤ (p.χ * tau * ell ^ p.γ) * D ^ (p.m - 1) :=
        mul_le_mul_of_nonneg_left hpowMono hcoef
      _ = p.χ * D ^ (p.m - 1) * tau * ell ^ p.γ := by ring
  have hreserveMono :
      chiPosHalfLineCeilingReserve p ell A D tau ≤
        chiPosCeilingGap p ell B -
          p.χ * B ^ (p.m - 1) * tau * ell ^ p.γ := by
    unfold chiPosHalfLineCeilingReserve
    linarith
  have htime : lam * (B - A) ≤ lam * (D - A) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hBle A) hlam.le
  have hbudget :
      lam * (D - A) ≤
        A * chiPosHalfLineCeilingReserve p ell A D tau := by
    simpa [lam] using
      chiPosHalfLineCeilingRate_mul_relaxation_le hApos hAD hreserve
  have hprod :
      A * chiPosHalfLineCeilingReserve p ell A D tau ≤
        B * (chiPosCeilingGap p ell B -
          p.χ * B ^ (p.m - 1) * tau * ell ^ p.γ) := by
    calc
      A * chiPosHalfLineCeilingReserve p ell A D tau ≤
          B * chiPosHalfLineCeilingReserve p ell A D tau :=
        mul_le_mul_of_nonneg_right hBge hreserve.le
      _ ≤ B * (chiPosCeilingGap p ell B -
          p.χ * B ^ (p.m - 1) * tau * ell ^ p.γ) :=
        mul_le_mul_of_nonneg_left hreserveMono hBpos.le
  have hm : B * B ^ (p.m - 1) = B ^ p.m :=
    mul_rpow_sub_one p.m p.hm hBpos.le
  have hbase :
      reactionFun p.α B +
          p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) =
        -(B * chiPosCeilingGap p ell B) := by
    have hgapExpand :
        B * chiPosCeilingGap p ell B =
          B * (B ^ p.α - 1) -
            p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) := by
      unfold chiPosCeilingGap
      calc
        B * (B ^ p.α - 1 -
            p.χ * (B ^ (p.m - 1) * (B ^ p.γ - ell ^ p.γ))) =
            B * (B ^ p.α - 1) -
              p.χ * (B * B ^ (p.m - 1)) *
                (B ^ p.γ - ell ^ p.γ) := by ring
        _ = B * (B ^ p.α - 1) -
            p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) := by rw [hm]
    rw [hgapExpand]
    unfold reactionFun
    ring
  have hweighted :
      reactionFun p.α B +
          p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) +
          p.χ * B ^ p.m * tau * ell ^ p.γ =
        -(B * (chiPosCeilingGap p ell B -
          p.χ * B ^ (p.m - 1) * tau * ell ^ p.γ)) := by
    rw [hbase]
    rw [← show B * (p.χ * B ^ (p.m - 1) * tau * ell ^ p.γ) =
        p.χ * B ^ p.m * tau * ell ^ p.γ by rw [← hm]; ring]
    ring
  change reactionFun p.α B +
      p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) +
      p.χ * B ^ p.m * tau * ell ^ p.γ ≤
        deriv (chiPosTargetCeiling A D lam) t
  rw [hBderiv, hweighted]
  linarith [htime, hbudget, hprod]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
theorem WholeLineChiPosCoMovingRestartData.time_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    {s z : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => d.q r z)
      (deriv (fun r : ℝ => d.q r z) s) s :=
  (d.time_operator hs).differentiableAt.hasDerivAt
theorem WholeLineChiPosCoMovingRestartData.space_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    {s z : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => d.q s y)
      (deriv (fun y : ℝ => d.q s y) z) z :=
  ((d.slice_contDiff_two hs).differentiable (by norm_num)).differentiableAt.hasDerivAt
theorem WholeLineChiPosCoMovingRestartData.space_deriv_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    {s z : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => deriv (fun x : ℝ => d.q s x) y)
      (deriv (fun y : ℝ => deriv (fun x : ℝ => d.q s x) y) z) z :=
  (d.slice_contDiff_two hs).differentiable_deriv_two.differentiableAt.hasDerivAt
/-- Expanded nondivergence-form PDE for a co-moving restart. -/
theorem WholeLineChiPosCoMovingRestartData.expanded_pde
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    {s z : ℝ} (hs : 0 < s) :
    deriv (fun r : ℝ => d.q r z) s =
      deriv (fun y : ℝ => deriv (fun x : ℝ => d.q s x) y) z +
        c * deriv (fun y : ℝ => d.q s y) z -
        p.χ *
          (p.m * (d.q s z) ^ (p.m - 1) *
              deriv (fun y : ℝ => d.q s y) z *
              deriv (frozenElliptic p (d.q s)) z +
            (d.q s z) ^ p.m *
              (frozenElliptic p (d.q s) z - (d.q s z) ^ p.γ)) +
        reactionFun p.α (d.q s z) := by
  have hiter : iteratedDeriv 2 (d.q s) z =
      deriv (fun y : ℝ => deriv (fun x : ℝ => d.q s x) y) z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  calc
    deriv (fun r : ℝ => d.q r z) s =
        paperWaveOperator p c (d.q s) (d.q s) z :=
      (d.time_operator hs).deriv
    _ = iteratedDeriv 2 (d.q s) z + c * deriv (d.q s) z -
          p.χ *
            (p.m * (d.q s z) ^ (p.m - 1) * deriv (d.q s) z *
                deriv (frozenElliptic p (d.q s)) z +
              (d.q s z) ^ p.m *
                (frozenElliptic p (d.q s) z - (d.q s z) ^ p.γ)) +
          reactionFun p.α (d.q s z) :=
      paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos p (d.positive hs)
    _ = _ := by rw [hiter]
/-- Apply the finite-slab weighted ceiling comparison on an arbitrary forward
time, using the regularity stored in a co-moving restart. -/
theorem WholeLineChiPosCoMovingRestartData.le_of_weighted_buffered_ceiling
    {p : CMParams} {u₀ : WholeLineBUC} {c t₀ G : ℝ}
    (d : WholeLineChiPosCoMovingRestartData p u₀ c t₀ G)
    (hchi : 0 < p.χ) {x₀ R Lhat M : ℝ} {a : ℝ → ℝ}
    (hR : 0 ≤ R) (hLhat : 0 ≤ Lhat) (hM : 0 ≤ M)
    (hLhatM : Lhat ≤ M) (hMG : M ≤ G)
    (hconta : Continuous a)
    (hqlocal : ∀ s, 0 ≤ s → ∀ x, x ≤ x₀ + R →
      d.q s x ∈ Set.Icc Lhat M)
    (harange : ∀ s, 0 ≤ s → a s ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, d.q 0 x ≤ a 0)
    (hbuffer : ∀ s, 0 ≤ s →
      ∀ x ∈ Set.Icc x₀ (x₀ + R), d.q s x ≤ a s)
    (htimea : ∀ ⦃s : ℝ⦄, 0 < s → HasDerivAt a (deriv a s) s)
    (hpdea : ∀ ⦃s : ℝ⦄, 0 < s →
      a s * (1 - (a s) ^ p.α) +
          p.χ * (a s) ^ p.m * ((a s) ^ p.γ - Lhat ^ p.γ) +
          p.χ * (a s) ^ p.m * (Real.exp (-R) / 2) * Lhat ^ p.γ ≤
        deriv a s) :
    ∀ s, 0 ≤ s → ∀ x ∈ Set.Iic x₀, d.q s x ≤ a s := by
  intro s hs x hx
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hcomp := leftHalfLine_le_of_weighted_buffered_chiPos_ceiling
    p hchi (T := T) (x₀ := x₀) (R := R) (c := c)
      (Lhat := Lhat) (M := M) (G := G) (q := d.q) (a := a)
      hT hR hLhat hM hLhatM hMG d.continuous hconta
      (fun r hr y => d.mem_Icc hr.1 y)
      (fun r hr y hy => hqlocal r hr.1 y hy)
      (fun r hr => harange r hr.1) hinit
      (fun r hr y hy => hbuffer r hr.1 y hy)
      (fun _r _y hr => d.time_hasDerivAt hr.1)
      (fun _r _y hr => d.space_hasDerivAt hr.1)
      (fun _r _y hr => d.space_deriv_hasDerivAt hr.1)
      (fun _r hr => htimea hr.1)
      (fun _r _y hr _hy => d.expanded_pde hr.1)
      (fun _r hr => hpdea hr.1)
  exact hcomp s ⟨hs, by dsimp [T]; linarith⟩ x hx
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : 0 < p.χ) (hchi_lt : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    (hceiling : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1) (c : ℝ)
    {G delta R cut Tbuf t₁ : ℝ}
    (old : ChiPosHalfLineRectangle p c
      (wholeLineCauchyGlobalU p u₀))
    (hMG : old.M ≤ G)
    (hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G)
    (hR : 0 ≤ R) (hcutR_old : cut + R ≤ old.cut)
    (targets : ChiPosHalfLineRoundTargets p old.ell old.M delta)
    (hbuffer : ∀ t, Tbuf ≤ t → ∀ z ∈ Set.Icc cut (cut + R),
      coMovingPath c (wholeLineCauchyGlobalU p u₀) t z ∈
        Set.Ioo targets.Lraw targets.Araw)
    (ht₁ : 0 < t₁) (hold_t₁ : old.start ≤ t₁) (hTbuf_t₁ : Tbuf ≤ t₁)
    (hfloor : ∀ t, t₁ ≤ t → ∀ z, z ≤ cut →
      targets.L ≤ coMovingPath c (wholeLineCauchyGlobalU p u₀) t z)
    (htail : p.χ * old.M ^ (p.m - 1) *
        (Real.exp (-R) / 2) * targets.L ^ p.γ <
      chiPosCeilingGap p targets.L targets.Araw) :
    ∃ t₂ : ℝ, t₁ ≤ t₂ ∧
      ∀ t, t₂ ≤ t → ∀ z, z ≤ cut →
        coMovingPath c (wholeLineCauchyGlobalU p u₀) t z ∈
          Set.Icc targets.L targets.A := by
  let tau : ℝ := Real.exp (-R) / 2
  have htau : 0 ≤ tau := by dsimp [tau]; positivity
  have hM : 0 ≤ old.M := zero_le_one.trans old.one_lt_M.le
  have hL : 0 ≤ targets.L :=
    (old.ell_pos.trans targets.ell_lt_L).le
  have hLM : targets.L ≤ old.M :=
    targets.L_lt_one.le.trans old.one_lt_M.le
  have hreserve :
      0 < chiPosHalfLineCeilingReserve p targets.L targets.Araw old.M tau :=
    chiPosHalfLineCeilingReserve_pos_of_tail_lt (by simpa [tau] using htail)
  let ceilingData := wholeLineCauchyGlobal_positiveCoMovingRestartData
    p hceiling u₀ hu₀ hleft c ht₁ hglobal
  have hceilingLocal : ∀ s, 0 ≤ s → ∀ z, z ≤ cut + R →
      ceilingData.q s z ∈ Set.Icc targets.L old.M := by
    intro s hs z hz
    rw [ceilingData.eq_global hs z]
    have htimeStart : old.start ≤ t₁ + s :=
      hold_t₁.trans (le_add_of_nonneg_right hs)
    constructor
    · by_cases hzcut : z ≤ cut
      · exact hfloor (t₁ + s) (le_add_of_nonneg_right hs) z hzcut
      · have hzbuffer : z ∈ Set.Icc cut (cut + R) :=
          ⟨(lt_of_not_ge hzcut).le, hz⟩
        exact targets.L_lt_Lraw.le.trans
          (hbuffer (t₁ + s)
            (hTbuf_t₁.trans (le_add_of_nonneg_right hs)) z hzbuffer).1.le
    · exact (old.bounds (t₁ + s) htimeStart z
        (hz.trans hcutR_old)).2
  let ceilingRate : ℝ :=
    chiPosHalfLineCeilingRate p targets.L targets.Araw old.M tau
  let ceilingBarrier : ℝ → ℝ :=
    chiPosTargetCeiling targets.Araw old.M ceilingRate
  have hceilingRate : 0 < ceilingRate := by
    exact chiPosHalfLineCeilingRate_pos
      (zero_lt_one.trans targets.one_lt_Araw)
      (targets.Araw_lt_A.trans targets.A_lt_M) hreserve
  have hceilingInit : ∀ z ∈ Set.Iic cut,
      ceilingData.q 0 z ≤ ceilingBarrier 0 := by
    intro z hz
    rw [show ceilingBarrier 0 = old.M by simp [ceilingBarrier]]
    exact (hceilingLocal 0 le_rfl z
      (hz.trans (by linarith [hR]))).2
  have hceilingRange : ∀ s, 0 ≤ s →
      ceilingBarrier s ∈ Set.Icc (0 : ℝ) old.M := by
    intro s hs
    have hlo : targets.Araw ≤ ceilingBarrier s :=
      chiPosTargetCeiling_ge_target
        (targets.Araw_lt_A.trans targets.A_lt_M).le
    have hhi : ceilingBarrier s ≤ old.M :=
      chiPosTargetCeiling_le_start
        (targets.Araw_lt_A.trans targets.A_lt_M).le hceilingRate.le hs
    exact ⟨(zero_lt_one.trans targets.one_lt_Araw).le.trans hlo, hhi⟩
  have hceilingAll : ∀ s, 0 ≤ s → ∀ z ∈ Set.Iic cut,
      ceilingData.q s z ≤ ceilingBarrier s := by
    apply ceilingData.le_of_weighted_buffered_ceiling
      (x₀ := cut) (R := R) (Lhat := targets.L) (M := old.M)
        (a := ceilingBarrier) hchi hR hL hM hLM hMG
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiPosTargetCeiling_hasDerivAt
        targets.Araw old.M ceilingRate s).continuousAt
    · exact hceilingLocal
    · exact hceilingRange
    · exact hceilingInit
    · intro s hs z hz
      rw [ceilingData.eq_global hs z]
      exact (hbuffer (t₁ + s)
        (hTbuf_t₁.trans (le_add_of_nonneg_right hs)) z hz).2.le.trans
          (chiPosTargetCeiling_ge_target
            (targets.Araw_lt_A.trans targets.A_lt_M).le)
    · intro s hs
      exact (chiPosTargetCeiling_hasDerivAt
        targets.Araw old.M ceilingRate s).differentiableAt.hasDerivAt
    · intro s hs
      have hb := chiPosTargetCeiling_tail_weighted_supersolution
        (p := p) (ell := targets.L) (A := targets.Araw) (D := old.M)
        (tau := tau) (t := s) hcritical hchi.le hchi_lt
        (old.ell_pos.trans targets.ell_lt_L) targets.L_lt_one.le
        targets.one_lt_Araw.le
        (targets.Araw_lt_A.trans targets.A_lt_M) htau hreserve hs.le
      simpa [ceilingBarrier, ceilingRate, tau, reactionFun] using hb
  have hceilingTend : Tendsto ceilingBarrier atTop (nhds targets.Araw) :=
    chiPosTargetCeiling_tendsto_target hceilingRate
  have hceilingNhd : Set.Iio targets.A ∈ nhds targets.Araw :=
    Iio_mem_nhds targets.Araw_lt_A
  obtain ⟨Sceiling, hSceiling⟩ := eventually_atTop.1
    (hceilingTend.eventually hceilingNhd)
  let sceiling : ℝ := max Sceiling 0
  have hsceiling : 0 ≤ sceiling := le_max_right Sceiling 0
  have hS_sceiling : Sceiling ≤ sceiling := le_max_left Sceiling 0
  let t₂ : ℝ := t₁ + sceiling
  refine ⟨t₂, by dsimp [t₂]; linarith, ?_⟩
  intro t ht z hz
  let s : ℝ := t - t₁
  have hs : 0 ≤ s := by dsimp [s, t₂] at ht ⊢; linarith
  have hsettled : Sceiling ≤ s := by
    dsimp [s, t₂] at ht ⊢
    linarith
  have hcomp := hceilingAll s hs z (Set.mem_Iic.mpr hz)
  rw [ceilingData.eq_global hs z] at hcomp
  have htime : t₁ + s = t := by dsimp [s]; ring
  rw [htime] at hcomp
  refine ⟨hfloor t (by dsimp [t₂] at ht; linarith) z hz, ?_⟩
  exact hcomp.trans (hSceiling s hsettled).le
