-- Prove2me | solution 1 for MBRLGuarantees.gap_invariant_under_state_bijection
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:19:48.762361+00:00
-- url     : https://prove2.me/submissions/0f547403-9372-4f1d-b330-a7ab093e2c82

import Mathlib
import Definitions.hex_81.hex_60.Def_MBRLGuarantees_Basic

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MBRLGuarantees

theorem _root_.solution {S S' A : Type*} [MeasurableSpace S]
    [MeasurableSpace S'] [MeasurableSpace A]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S × A → ℝ) (hRm : Measurable R) (hRb : ∃ C, ∀ x, |R x| ≤ C)
    (T : S ≃ᵐ S') (mhat mstar : S × A → S) (hmhat : Measurable mhat) (hmstar : Measurable mstar)
    (p : S → A) (hp : Measurable p)
    (mhatT mstarT : S' × A → S') (hmhatT : Measurable mhatT) (hmstarT : Measurable mstarT)
    (hmhatT_eq : ∀ x, mhatT x = T (mhat (T.symm x.1, x.2)))
    (hmstarT_eq : ∀ x, mstarT x = T (mstar (T.symm x.1, x.2)))
    (pT : S' → A) (hpT : Measurable pT) (hpT_eq : ∀ x, pT x = p (T.symm x)) (s : S) (a : A) :
    gapFn γ (fun x : S' × A => R (T.symm x.1, x.2)) (Kernel.deterministic pT hpT)
        (Kernel.deterministic mhatT hmhatT) (Kernel.deterministic mstarT hmstarT) (T s) a =
      gapFn γ R (Kernel.deterministic p hp) (Kernel.deterministic mhat hmhat)
        (Kernel.deterministic mstar hmstar) s a := by
  have vi_sk(m : S × A → S) (hm : Measurable m) (p : S → A) (hp : Measurable p) :
      stateKernel (Kernel.deterministic p hp) (Kernel.deterministic m hm) =
        Kernel.deterministic (fun s => m (s, p s)) (hm.comp (measurable_id.prodMk hp)) := by
    ext s B hB
    rw [stateKernel, Kernel.snd_apply' _ _ hB, Kernel.compProd_apply (measurable_snd hB),
      Kernel.deterministic_apply, lintegral_dirac']
    · rw [Kernel.deterministic_apply, Kernel.deterministic_apply]
      rfl
    · show Measurable fun b => (Kernel.deterministic m hm (s, b)) B
      exact (Kernel.measurable_coe _ hB).comp measurable_prodMk_left
  have vi_iter (f : S → S) (hf : Measurable f) (t : ℕ) :
      iterKernel (Kernel.deterministic f hf) t = Kernel.deterministic (f^[t]) (hf.iterate t) := by
    induction t with
    | zero => rfl
    | succ n ih =>
      rw [iterKernel, ih, Kernel.deterministic_comp_deterministic]
      ext x : 1
      rw [Kernel.deterministic_apply, Kernel.deterministic_apply, Function.iterate_succ']
  have vi_er(R : S × A → ℝ) (hRm : Measurable R) (p : S → A) (hp : Measurable p) (s : S) :
      expReward R (Kernel.deterministic p hp) s = R (s, p s) := by
    unfold expReward
    rw [Kernel.deterministic_apply]
    exact integral_dirac' (fun a => R (s, a)) _ (hRm.comp measurable_prodMk_left).stronglyMeasurable
  have vi_term(R : S × A → ℝ) (hRm : Measurable R) (m : S × A → S) (hm : Measurable m)
      (p : S → A) (hp : Measurable p) (t : ℕ) (s : S) :
      ∫ s', expReward R (Kernel.deterministic p hp) s'
          ∂(iterKernel (stateKernel (Kernel.deterministic p hp) (Kernel.deterministic m hm)) t s) =
        R ((fun x => m (x, p x))^[t] s, p ((fun x => m (x, p x))^[t] s)) := by
    rw [vi_sk, vi_iter, Kernel.deterministic_apply]
    have e : (fun s' => expReward R (Kernel.deterministic p hp) s') = fun s' => R (s', p s') :=
      funext fun s' => vi_er R hRm p hp s'
    rw [e]
    exact integral_dirac' (fun s' => R (s', p s')) _
      (hRm.comp (measurable_id.prodMk hp)).stronglyMeasurable
  have vit_sk(m : S' × A → S') (hm : Measurable m) (p : S' → A) (hp : Measurable p) :
      stateKernel (Kernel.deterministic p hp) (Kernel.deterministic m hm) =
        Kernel.deterministic (fun s => m (s, p s)) (hm.comp (measurable_id.prodMk hp)) := by
    ext s B hB
    rw [stateKernel, Kernel.snd_apply' _ _ hB, Kernel.compProd_apply (measurable_snd hB),
      Kernel.deterministic_apply, lintegral_dirac']
    · rw [Kernel.deterministic_apply, Kernel.deterministic_apply]
      rfl
    · show Measurable fun b => (Kernel.deterministic m hm (s, b)) B
      exact (Kernel.measurable_coe _ hB).comp measurable_prodMk_left
  have vit_iter (f : S' → S') (hf : Measurable f) (t : ℕ) :
      iterKernel (Kernel.deterministic f hf) t = Kernel.deterministic (f^[t]) (hf.iterate t) := by
    induction t with
    | zero => rfl
    | succ n ih =>
      rw [iterKernel, ih, Kernel.deterministic_comp_deterministic]
      ext x : 1
      rw [Kernel.deterministic_apply, Kernel.deterministic_apply, Function.iterate_succ']
  have vit_er(R : S' × A → ℝ) (hRm : Measurable R) (p : S' → A) (hp : Measurable p) (s : S') :
      expReward R (Kernel.deterministic p hp) s = R (s, p s) := by
    unfold expReward
    rw [Kernel.deterministic_apply]
    exact integral_dirac' (fun a => R (s, a)) _ (hRm.comp measurable_prodMk_left).stronglyMeasurable
  have vit_term(R : S' × A → ℝ) (hRm : Measurable R) (m : S' × A → S') (hm : Measurable m)
      (p : S' → A) (hp : Measurable p) (t : ℕ) (s : S') :
      ∫ s', expReward R (Kernel.deterministic p hp) s'
          ∂(iterKernel (stateKernel (Kernel.deterministic p hp) (Kernel.deterministic m hm)) t s) =
        R ((fun x => m (x, p x))^[t] s, p ((fun x => m (x, p x))^[t] s)) := by
    rw [vit_sk, vit_iter, Kernel.deterministic_apply]
    have e : (fun s' => expReward R (Kernel.deterministic p hp) s') = fun s' => R (s', p s') :=
      funext fun s' => vit_er R hRm p hp s'
    rw [e]
    exact integral_dirac' (fun s' => R (s', p s')) _
      (hRm.comp (measurable_id.prodMk hp)).stronglyMeasurable
  have hRT : Measurable (fun x : S' × A => R (T.symm x.1, x.2)) :=
    hRm.comp ((T.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hV : ∀ x, stateValue γ (fun y : S' × A => R (T.symm y.1, y.2))
      (Kernel.deterministic pT hpT) (Kernel.deterministic mhatT hmhatT) (T x) =
      stateValue γ R (Kernel.deterministic p hp) (Kernel.deterministic mhat hmhat) x := by
    intro x
    unfold stateValue
    apply tsum_congr
    intro n
    rw [vit_term _ hRT, vi_term _ hRm]
    have key : (fun z => mhatT (z, pT z))^[n] (T x) = T ((fun z => mhat (z, p z))^[n] x) := by
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hmhatT_eq, hpT_eq]
        simp
    rw [key, hpT_eq]
    simp
  have hmV : Measurable (stateValue γ R (Kernel.deterministic p hp) (Kernel.deterministic mhat hmhat)) := by
    unfold stateValue
    simp_rw [vi_term _ hRm]
    apply Measurable.tsum
    intro n
    have hi := (hmhat.comp (measurable_id.prodMk hp)).iterate n
    exact measurable_const.mul (hRm.comp (hi.prodMk (hp.comp hi)))
  have hmVT : Measurable (stateValue γ (fun y : S' × A => R (T.symm y.1, y.2))
      (Kernel.deterministic pT hpT) (Kernel.deterministic mhatT hmhatT)) := by
    convert hmV.comp T.symm.measurable using 1
    funext x
    simpa using hV (T.symm x)
  simp only [gapFn, Kernel.deterministic_apply, integral_dirac' _ _ hmV.stronglyMeasurable,
    integral_dirac' _ _ hmVT.stronglyMeasurable, hmhatT_eq, hmstarT_eq, T.symm_apply_apply, hV]

end MBRLGuarantees
