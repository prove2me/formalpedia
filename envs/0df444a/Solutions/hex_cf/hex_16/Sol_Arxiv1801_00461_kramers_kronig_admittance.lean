-- Prove2me | solution 1 for Arxiv1801_00461.kramers_kronig_admittance
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:04:33.745499+00:00
-- url     : https://prove2.me/submissions/004223b3-89d0-4850-b7fc-ce164dcd628f

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_d2.hex_74.Thm_Arxiv1801_00461_kramers_kronig_conductivity
import Theorems.hex_8a.hex_5b.Thm_Arxiv1801_00461_kramers_kronig_omega_permittivity

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma hilbert_eq_of_hasHilbert {f : ℝ → ℝ} {ω v : ℝ} (h : HasHilbert f ω v) :
    hilbert f ω = v :=
  h.2.limUnder_eq

private lemma hasHilbert_add {f g : ℝ → ℝ} {ω u v : ℝ}
    (hf : HasHilbert f ω u) (hg : HasHilbert g ω v) :
    HasHilbert (fun a => f a + g a) ω (u + v) := by
  constructor
  · filter_upwards [hf.1, hg.1] with δ h1 h2
    have hsum := h1.add h2
    refine hsum.congr (Filter.Eventually.of_forall fun a => ?_)
    dsimp only [Pi.add_apply]
    ring
  · have hlim := hf.2.add hg.2
    refine hlim.congr' ?_
    filter_upwards [hf.1, hg.1] with δ h1 h2
    unfold hilbertTrunc
    rw [← mul_add, ← integral_add h1 h2]
    congr 1
    congr 1 with a
    ring

private lemma hasHilbert_sub {f g : ℝ → ℝ} {ω u v : ℝ}
    (hf : HasHilbert f ω u) (hg : HasHilbert g ω v) :
    HasHilbert (fun a => f a - g a) ω (u - v) := by
  constructor
  · filter_upwards [hf.1, hg.1] with δ h1 h2
    have hsub := h1.sub h2
    refine hsub.congr (Filter.Eventually.of_forall fun a => ?_)
    dsimp only [Pi.sub_apply]
    ring
  · have hlim := hf.2.sub hg.2
    refine hlim.congr' ?_
    filter_upwards [hf.1, hg.1] with δ h1 h2
    unfold hilbertTrunc
    rw [← mul_sub, ← integral_sub h1 h2]
    congr 1
    congr 1 with a
    ring

private lemma admDev_eq (sigInf : ℝ → ℂ) (dsig : ℝ → ℝ) (eps0 : ℝ) (chi : ℝ → ℝ) (ω : ℝ) :
    admDev sigInf dsig eps0 chi ω = condDev dsig ω + Complex.I * ((ω : ℂ) * permDev eps0 chi ω) := by
  unfold admDev admittance admittanceInf condFreq permittivity permDev causalFT
  have hmul : (eps0 : ℂ) * ∫ τ in Set.Ioi (0 : ℝ), (chi τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)) =
      ∫ τ in Set.Ioi (0 : ℝ), ((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ)) := by
    rw [← integral_const_mul]
    congr 1 with τ
    push_cast
    ring
  rw [← hmul]
  ring

theorem solution (sigInf : ℝ → ℂ) (dsig : ℝ → ℝ) (hdsig : IntegrableOn dsig (Set.Ioi 0))
    (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ) (hchi : IntegrableOn chi (Set.Ioi 0))
    (hdecay : Tendsto (fun a : ℝ => (a : ℂ) * permDev eps0 chi a) (cocompact ℝ) (𝓝 0)) :
    (∀ ω : ℝ, (admDev sigInf dsig eps0 chi ω).re =
        (condDev dsig ω).re - hilbert (fun a => a * (permDev eps0 chi a).re) ω ∧
      (admDev sigInf dsig eps0 chi ω).im =
        ω * (permDev eps0 chi ω).re + hilbert (fun a => (condDev dsig a).re) ω) ∧
    (∀ ω : ℝ, HasHilbert (fun a => (admDev sigInf dsig eps0 chi a).re) ω (admDev sigInf dsig eps0 chi ω).im ∧
      HasHilbert (fun a => (admDev sigInf dsig eps0 chi a).im) ω (-(admDev sigInf dsig eps0 chi ω).re)) := by
  have hdsig1 : IntegrableOn (fun t => dsig t * 1) (Set.Ioi 0) := by simpa using hdsig
  have hkk_c : ∀ ω : ℝ,
      HasHilbert (fun a => (condDev dsig a).re) ω (condDev dsig ω).im ∧
      HasHilbert (fun a => (condDev dsig a).im) ω (-(condDev dsig ω).re) := by
    intro ω
    have h := (kramers_kronig_conductivity dsig (fun _ => 1) hdsig1).2.2.2.2.1 ω
    have hfun : (fun t : ℝ => dsig t * (1 : ℝ)) = dsig := by ext t; ring
    rwa [hfun] at h
  have hkk_p := kramers_kronig_omega_permittivity eps0 heps0 chi hchi hdecay
  have hre_adm : ∀ a : ℝ, (admDev sigInf dsig eps0 chi a).re =
      (condDev dsig a).re - a * (permDev eps0 chi a).im := by
    intro a
    rw [admDev_eq]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have him_adm : ∀ a : ℝ, (admDev sigInf dsig eps0 chi a).im =
      (condDev dsig a).im + a * (permDev eps0 chi a).re := by
    intro a
    rw [admDev_eq]
    simp [Complex.mul_re, Complex.mul_im]
  constructor
  · intro ω
    have hp := hilbert_eq_of_hasHilbert (hkk_p ω).1
    have hc := hilbert_eq_of_hasHilbert (hkk_c ω).1
    rw [hre_adm ω, him_adm ω, hp, hc]
    exact ⟨rfl, by ring⟩
  · intro ω
    constructor
    · have hsub := hasHilbert_sub (hkk_c ω).1 (hkk_p ω).2
      have hfun : (fun a : ℝ => (condDev dsig a).re - a * (permDev eps0 chi a).im) =
          (fun a : ℝ => (admDev sigInf dsig eps0 chi a).re) := funext fun a => (hre_adm a).symm
      rw [hfun] at hsub
      have hval : (condDev dsig ω).im - -(ω * (permDev eps0 chi ω).re) =
          (admDev sigInf dsig eps0 chi ω).im := by
        rw [him_adm ω]; ring
      rwa [hval] at hsub
    · have hadd := hasHilbert_add (hkk_c ω).2 (hkk_p ω).1
      have hfun : (fun a : ℝ => (condDev dsig a).im + a * (permDev eps0 chi a).re) =
          (fun a : ℝ => (admDev sigInf dsig eps0 chi a).im) := funext fun a => (him_adm a).symm
      rw [hfun] at hadd
      have hval : -(condDev dsig ω).re + ω * (permDev eps0 chi ω).im =
          -(admDev sigInf dsig eps0 chi ω).re := by
        rw [hre_adm ω]; ring
      rwa [hval] at hadd
