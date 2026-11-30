-- Prove2me | solution 1 for Kyprianou.Ch06.geometricWalkSelectorsMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:34:35.789459+00:00
-- url     : https://prove2.me/submissions/9f84aed7-4796-4f2d-8c99-09291143be1d

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    Measurable high ∧
    Measurable low ∧
    Measurable G ∧
    Measurable D ∧
    Measurable Gfirst ∧
    Measurable Dfirst ∧
    Measurable N := by
  classical
  dsimp only
  have hH (F : Nat → Omega → Real) (hF : ∀ n, Measurable (F n)) :
      Measurable (fun w => sSup ((fun n => F n w) '' {n | n ≤ Gamma w})) := by
    have h : Measurable (fun w => ⨆ n : Nat, if n ≤ Gamma w then F n w else F 0 w) :=
      Measurable.iSup fun n => Measurable.ite
        (measurableSet_le measurable_const hGammaMeas) (hF n) (hF 0)
    convert h using 1
    funext w
    congr 1
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, if_pos (show n ≤ Gamma w from hn)⟩
    · rintro ⟨n, rfl⟩
      by_cases hn : n ≤ Gamma w
      · exact ⟨n, hn, by simp [hn]⟩
      · exact ⟨0, Nat.zero_le _, by simp [hn]⟩
  have hL : Measurable (fun w => sInf ((fun n => S n w) '' {n | n ≤ Gamma w})) := by
    have h : Measurable (fun w => ⨅ n : Nat, if n ≤ Gamma w then S n w else S 0 w) :=
      Measurable.iInf fun n => Measurable.ite
        (measurableSet_le measurable_const hGammaMeas) (hSMeas n) (hSMeas 0)
    convert h using 1
    funext w
    congr 1
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, if_pos (show n ≤ Gamma w from hn)⟩
    · rintro ⟨n, rfl⟩
      by_cases hn : n ≤ Gamma w
      · exact ⟨n, hn, by simp [hn]⟩
      · exact ⟨0, Nat.zero_le _, by simp [hn]⟩
  have hU := hH S hSMeas
  have hLast (F : Omega → Real) (hF : Measurable F) :
      Measurable (fun w => sSup {n : Nat | n ≤ Gamma w ∧ S n w = F w}) := by
    have h : Measurable (fun w => ⨆ n : Nat, if n ≤ Gamma w ∧ S n w = F w then n else 0) :=
      Measurable.iSup fun n => Measurable.ite
        ((measurableSet_le measurable_const hGammaMeas).inter
          (measurableSet_eq_fun (hSMeas n) hF)) measurable_const measurable_const
    convert h using 1
    funext w
    change sSup _ = sSup _
    apply le_antisymm
    · apply csSup_le'
      intro n hn
      apply le_csSup
      · exact ⟨Gamma w, by rintro _ ⟨i, rfl⟩; dsimp only; split_ifs <;> omega⟩
      · exact ⟨n, if_pos (show n ≤ Gamma w ∧ S n w = F w from hn)⟩
    · apply csSup_le'
      rintro _ ⟨n, rfl⟩
      dsimp only
      split_ifs with hn
      · exact le_csSup ⟨Gamma w, fun i (hi : i ≤ Gamma w ∧ S i w = F w) => hi.1⟩ hn
      · exact Nat.zero_le _
  have hFirst (F : Omega → Real) (hF : Measurable F) :
      Measurable (fun w => sInf {n : Nat | n ≤ Gamma w ∧ S n w = F w}) := by
    have h : Measurable (fun w => ⨅ n : Nat, if n ≤ Gamma w ∧ S n w = F w
        then (n : WithTop Nat) else ⊤) :=
      Measurable.iInf fun n => Measurable.ite
        ((measurableSet_le measurable_const hGammaMeas).inter
          (measurableSet_eq_fun (hSMeas n) hF)) measurable_const measurable_const
    have hm : Measurable (fun w => (⨅ n : Nat, if n ≤ Gamma w ∧ S n w = F w
        then (n : WithTop Nat) else ⊤).untopD 0) :=
      (measurable_of_countable _).comp h
    convert hm using 1
    funext w
    by_cases he : ∃ n : Nat, n ≤ Gamma w ∧ S n w = F w
    · obtain ⟨n, hn⟩ := he
      let A : Set Nat := {i | i ≤ Gamma w ∧ S i w = F w}
      have hne : A.Nonempty := ⟨n, hn⟩
      have hmem : sInf A ∈ A := Nat.sInf_mem hne
      have hEq : (⨅ i : Nat, if i ≤ Gamma w ∧ S i w = F w then
          (i : WithTop Nat) else ⊤) = ((sInf A : Nat) : WithTop Nat) := by
        apply le_antisymm
        · exact (iInf_le _ (sInf A)).trans (by simp [show sInf A ≤ Gamma w ∧ S (sInf A) w = F w from hmem])
        · apply le_iInf
          intro i
          split_ifs with hi
          · exact_mod_cast (Nat.sInf_le (show i ∈ A from hi))
          · exact le_top
      rw [hEq]
      rfl
    · have hEmpty : {n : Nat | n ≤ Gamma w ∧ S n w = F w} = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hn => he ⟨n, hn⟩
      rw [hEmpty]
      simp [show ∀ n : Nat, ¬ (n ≤ Gamma w ∧ S n w = F w) from fun n hn => he ⟨n, hn⟩]
  have hN : Measurable (fun w => sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n w})) := by
    have h : Measurable (fun w => ⨅ n : Nat, if 0 < n ∧ 0 < S n w then
        (n : WithTop Nat) else ⊤) :=
      Measurable.iInf fun n => Measurable.ite
        ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (hSMeas n)))
        measurable_const measurable_const
    convert h using 1
    funext w
    apply le_antisymm
    · apply le_iInf
      intro n
      split_ifs with hn
      · exact sInf_le ⟨n, hn, rfl⟩
      · exact le_top
    · apply le_sInf
      rintro _ ⟨n, hn, rfl⟩
      exact (iInf_le _ n).trans (by rw [if_pos (show 0 < n ∧ 0 < S n w from hn)])
  exact ⟨hU, hL, hLast _ hU, hLast _ hL, hFirst _ hU, hFirst _ hL, hN⟩
