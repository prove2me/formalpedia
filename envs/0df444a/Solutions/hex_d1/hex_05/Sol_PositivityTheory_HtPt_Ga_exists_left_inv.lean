-- Prove2me | solution 1 for PositivityTheory.HtPt.Ga.exists_left_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:57:11.518513+00:00
-- url     : https://prove2.me/submissions/bb99f0e0-8bbb-493e-b7f1-7d4d3d378dd1

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
namespace PositivityTheory.HtPt.Ga
theorem _root_.solution {B : Type} [CommRing B] {n : ℕ} (φ : ZMod n →+* B) (c : 𝓞 E ≃+* 𝓞 E)
    (hc : ∀ a, c (c a) = a) (e : (Fin N → 𝓞 E) →+ (Fin N → 𝓞 E) →+ ZMod n)
    (adj : ∀ (a : 𝓞 E) (x y : Fin N → 𝓞 E), e (a • x) y = e x (c a • y))
    (surj : ∀ f : (Fin N → 𝓞 E) →+ ZMod n, ∃ x, e x = f)
    (s : 𝓞 E →+* B) (cc u : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → B) (hu : ∑ k, u k * cc k = 1)
    (hcc : ∀ (a : 𝓞 E) l, ∑ k, cc k *
      (((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E k) l : ℤ) : B) = s a * cc l) :
    ∃ β : Matrix (Fin N) (Fin N) B, ∀ j₀ j, ∑ i, β j₀ i *
      (∑ k, cc k * φ (e (Pi.single i (RingOfIntegers.basis E k)) (Pi.single j 1))) =
        if j₀ = j then 1 else 0 := by
  classical
  set b := RingOfIntegers.basis E with hb
  let Λ : (Fin N → 𝓞 E) → (Fin N → 𝓞 E) → B := fun x y => ∑ k, cc k * φ (e (b k • x) y)
  have Λadd : ∀ x x' y, Λ (x + x') y = Λ x y + Λ x' y := by
    intro x x' y
    simp only [Λ, smul_add, map_add, AddMonoidHom.add_apply, mul_add, Finset.sum_add_distrib]
  have Λsmul : ∀ (a : 𝓞 E) x y, Λ (a • x) y = s a * Λ x y := by
    intro a x y
    have h1 : ∀ k, b k • a • x = ∑ l, (b.repr (a * b k) l) • (b l • x) := by
      intro k
      rw [smul_smul, mul_comm]
      conv_lhs => rw [← b.sum_repr (a * b k)]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_assoc]
    have h2 : ∀ k, φ (e (b k • a • x) y) = ∑ l, ((b.repr (a * b k) l : ℤ) : B) * φ (e (b l • x) y) := by
      intro k
      rw [h1, map_sum, AddMonoidHom.finset_sum_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul, zsmul_eq_mul]
    simp only [Λ, h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, ← hcc a l, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  let Λh : (Fin N → 𝓞 E) → (Fin N → 𝓞 E) →+ B := fun y =>
    AddMonoidHom.mk' (fun x => Λ x y) (fun x x' => Λadd x x' y)
  have hdec : ∀ x y, Λ x y = ∑ i, s (x i) * Λ (Pi.single i 1) y := by
    intro x y
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin N → 𝓞 E) := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      refine Finset.sum_congr rfl fun i _ => ?_
      funext j
      simp [Pi.single_apply]
    have := congrArg (Λh y) hx
    rw [map_sum] at this
    simpa [Λh, Λsmul] using this
  let f : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E) → (Fin N → 𝓞 E) →+ ZMod n := fun q =>
    AddMonoidHom.mk' (fun y => ((b.repr (c (y q.1)) q.2 : ℤ) : ZMod n)) (by
      intro y y'
      simp only [Pi.add_apply, map_add, Finsupp.add_apply, Int.cast_add])
  choose x hx using fun q => surj (f q)
  have hΛx : ∀ j₀ l j, Λ (x (j₀, l)) (Pi.single j 1) = if j₀ = j then cc l else 0 := by
    intro j₀ l j
    have hk : ∀ k, e (b k • x (j₀, l)) (Pi.single j 1) =
        ((b.repr (c ((Pi.single j (c (b k)) : Fin N → 𝓞 E) j₀)) l : ℤ) : ZMod n) := by
      intro k
      rw [adj, hx]
      have : (c (b k) • (Pi.single j 1 : Fin N → 𝓞 E)) = Pi.single j (c (b k)) := by
        funext i
        simp [Pi.single_apply]
      rw [this]
      rfl
    simp only [Λ, hk]
    split_ifs with hj
    · subst hj
      simp only [Pi.single_eq_same, hc, Basis.repr_self, Finsupp.single_apply]
      simp
    · simp [Pi.single_apply, hj]
  refine ⟨Matrix.of fun j₀ i => ∑ l, u l * s (x (j₀, l) i), ?_⟩
  intro j₀ j
  have hΓ : ∀ i, (∑ k, cc k * φ (e (Pi.single i (b k)) (Pi.single j 1))) = Λ (Pi.single i 1) (Pi.single j 1) := by
    intro i
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (Pi.single i (b k) : Fin N → 𝓞 E) = b k • Pi.single i 1 from by
      funext i'
      simp [Pi.single_apply]]
  simp only [hΓ, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ l, ∑ i, u l * s (x (j₀, l) i) * Λ (Pi.single i 1) (Pi.single j 1) = u l * (if j₀ = j then cc l else 0) := by
    intro l
    rw [← hΛx, hdec (x (j₀, l)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [this]
  split_ifs
  · simpa using hu
  · simp
end PositivityTheory.HtPt.Ga
