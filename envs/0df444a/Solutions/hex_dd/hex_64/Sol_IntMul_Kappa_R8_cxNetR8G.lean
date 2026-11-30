-- Prove2me | solution 1 for IntMul.Kappa.R8.cxNetR8G
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T23:36:58.190326+00:00
-- url     : https://prove2.me/submissions/27cc5148-bb49-492e-8d85-7e1a6203eba0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1d.hex_6c.Thm_IntMul_Kappa_R8_cxR8_assemble_of_first_alternating_gate
import Theorems.hex_9a.hex_de.Thm_CxH24_transport_first_on_wider_register
import Theorems.hex_a8.hex_65.Thm_IntMul_BinaryPhase_residual_normal_form
import Mathlib

open Matrix IntMul.Kappa IntMul.Kappa.R6 IntMul.Kappa.R6.Cx IntMul.Kappa.R6.IL3H
open P8Lift Butterfly CxGaussSigned CxPlaneReuse CxPlaneFourier

private def firstPairing : LinearMap.BilinForm Bit (Vector 2) where
  toFun u := {
    toFun := fun v => u 0 * v 1 + u 1 * v 0
    map_add' := by intro x y; simp only [Pi.add_apply]; ring
    map_smul' := by intro a v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    change (x 0 + y 0) * v 1 + (x 1 + y 1) * v 0 = _
    change _ = (x 0 * v 1 + x 1 * v 0) + (y 0 * v 1 + y 1 * v 0)
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro v
    change (a * x 0) * v 1 + (a * x 1) * v 0 = a * (x 0 * v 1 + x 1 * v 0)
    ring

private def firstWeight (z : Vector 2) : ZMod 4 :=
  if z = coords 1 0 then 2 else 0

private lemma firstWeight_polar (z w : Vector 2) :
    firstWeight (z + w) = firstWeight z + firstWeight w +
      IntMul.BinaryPhase.twice (firstPairing z w) := by
  revert z w
  decide +kernel

private lemma firstPairing_gram (z w : Vector 2) :
    firstPairing z w = gram CxH24.firstPlane z w := by
  revert z w
  decide +kernel

private lemma firstWeight_raw (z : Vector 2) :
    (firstWeight z).val = rawWeight CxH24.firstPlane z % 4 := by
  revert z
  decide +kernel

private lemma bitPhase (x : Bit) :
    phaseBit false x = Complex.I ^ x.val := by
  have cases (y : Bit) : y = 0 ∨ y = 1 := by revert y; decide
  rcases cases x with rfl | rfl <;> norm_num [phaseBit, Bit]

private lemma encodedPhase (a : ZMod 4) :
    (IntMul.BinaryPhase.phase a : ℂ) = Complex.I ^ a.val := by
  change GaussianInt.toComplex ((Zsqrtd.sqrtd : GaussianInt)^a.val) = _
  have liftI : GaussianInt.toComplex (Zsqrtd.sqrtd : GaussianInt) = Complex.I := by
    norm_num [Zsqrtd.sqrtd, GaussianInt.toComplex_def']
  rw [map_pow, liftI]

private lemma phaseFirst (z : Vector 2) :
    weightPhase CxH24.firstPlane (fun _ => false) z =
      (IntMul.BinaryPhase.phase (firstWeight z) : ℂ) := by
  rw [encodedPhase, firstWeight_raw]
  calc
    weightPhase CxH24.firstPlane (fun _ => false) z =
        Complex.I ^ (rawWeight CxH24.firstPlane z) := by
      unfold weightPhase rawWeight
      simp_rw [bitPhase]
      rw [Finset.prod_pow_eq_pow_sum]
    _ = Complex.I ^ (rawWeight CxH24.firstPlane z % 4) := Complex.I_pow_eq_pow_mod _

private lemma signAgreement (b : Bit) :
    CxGaussSigned.sign b = IntMul.BinaryPhase.sign b := by
  fin_cases b <;> norm_num [CxGaussSigned.sign, IntMul.BinaryPhase.sign, ZMod.val] <;>
    first | rfl | exact one_ne_zero

private lemma modelFirst (u v : Vector 2) :
    modelKernel CxH24.firstPlane u v =
      (∑ z : Vector 2, (IntMul.BinaryPhase.phase (firstWeight z) : ℂ) *
        IntMul.BinaryPhase.sign (firstPairing z (u + v))) / (2 : ℂ) ^ Fintype.card (Fin 2) := by
  have denominator : (2 : ℂ) ^ Fintype.card (Fin 2) = 4 := by
    norm_num [Fintype.card_fin]
  rw [denominator]
  unfold modelKernel
  apply congrArg (fun a : ℂ => a / 4)
  apply Finset.sum_congr rfl
  intro z _
  rw [phaseFirst, firstPairing_gram, signAgreement]

theorem solution :
    ∃ T, ∃ J : Prop8IfaceH 12869228 T 576 Jain.cxR8, ∃ A, GClassH J A := by
  classical
  have hNondegenerate : firstPairing.Nondegenerate := by
    constructor
    · change ∀ z : Vector 2, (∀ w : Vector 2, firstPairing z w = 0) → z = 0
      decide +kernel
    · change ∀ w : Vector 2, (∀ z : Vector 2, firstPairing z w = 0) → w = 0
      decide +kernel
  have zeroWeight : firstWeight 0 = 0 := by decide +kernel
  obtain ⟨eL, eR, ε, dL, dR, he, hL, hR, normal⟩ :=
    IntMul.BinaryPhase.residual_normal_form firstPairing hNondegenerate firstWeight
      zeroWeight firstWeight_polar (Pi.basisFun Bit (Fin 2))
  have model (u v : Vector 2) :
      modelKernel CxH24.firstPlane u v =
        ε * dL u * IntMul.BinaryPhase.tensorKernel (eL u) (eR v) * dR v :=
    (modelFirst u v).trans (normal u v)
  obtain ⟨l, _, widths, _, evaluate⟩ := CxH24.transport_first_on_wider_register 574
  obtain ⟨T, A, role, before, placed, after, placedWidths, noGate, _sameRole, small,
      hist, allowed, correct⟩ :=
    IntMul.Kappa.R8.cxR8_assemble_of_first_alternating_gate l eL eR ε dL dR
      ⟨he, hL, hR⟩ model (by
        intro κ _ _ x y
        simpa only [model] using
          evaluate κ 24 CxH24.firstPlane (fun _ => rfl) (fun _ _ => rfl) x y)
  let net := before ++ placed ++ after
  have hSmall : ∀ w ∈ net.filterMap HStep.width, w < 576 := by
    intro w hw
    simp only [net, List.filterMap_append, placedWidths, widths, List.mem_append,
      List.mem_singleton] at hw
    rcases hw with (h | rfl) | h
    · apply small w
      simp only [List.filterMap_append, List.mem_append]
      exact Or.inl h
    · decide
    · apply small w
      simp only [List.filterMap_append, List.mem_append]
      exact Or.inr h
  have hHist : ((net.filterMap HStep.width : List ℕ) : Multiset ℕ) = histMS Jain.cxR8 := by
    have single : (([2] : List ℕ) : Multiset ℕ) = ({2} : Multiset ℕ) := by rfl
    simpa only [net, List.filterMap_append, placedWidths, widths, ← Multiset.coe_add,
      single, add_assoc, add_left_comm, add_comm] using hist
  let J : Prop8IfaceH 12869228 T 576 Jain.cxR8 := ⟨net, hSmall, hHist, correct⟩
  refine ⟨T, J, A, ?_⟩
  intro G hG
  apply allowed G
  change HStep.gate G ∈ before ++ placed ++ after at hG
  simp only [List.mem_append] at hG ⊢
  rcases hG with (hb | hp) | ha
  · exact Or.inl hb
  · exact (noGate G hp).elim
  · exact Or.inr ha
