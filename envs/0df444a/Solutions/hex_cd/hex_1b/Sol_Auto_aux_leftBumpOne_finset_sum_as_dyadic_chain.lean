-- Prove2me | solution 1 for Auto.aux_leftBumpOne_finset_sum_as_dyadic_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:21.965235+00:00
-- url     : https://prove2.me/submissions/a18b4500-5e8a-48e0-9691-83649e34b481

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (kappa : Finset ℤ)
    (hkappa : kappa.Nonempty) :
    ∃ (K : ℕ) (_ : 0 < K) (_ : K = kappa.card) (q : aux_dyadicChain K),
      ∀ F : ℤ → ℝ≥0∞,
        (∑ k ∈ kappa, F k) = ∑ j : Fin K, F (q.1 j.castSucc) := by
  classical
  obtain ⟨M, hcard⟩ : ∃ M : ℕ, kappa.card = M + 1 := by
    have hpos : 0 < kappa.card := Finset.card_pos.mpr hkappa
    refine ⟨kappa.card - 1, ?_⟩
    omega
  let e : Fin (M + 1) ↪o ℤ := kappa.orderEmbOfFin hcard
  let qfun : Fin (M + 2) → ℤ :=
    Fin.lastCases (e (Fin.last M) + 1) e
  have hqfun : StrictMono qfun := by
    intro i j hij
    by_cases hj : j = Fin.last (M + 1)
    · subst j
      change i.1 < M + 1 at hij
      let i' : Fin (M + 1) := ⟨i.1, by omega⟩
      have hi : i = i'.castSucc := by rfl
      rw [hi]
      simp only [qfun, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hle : e i' ≤ e (Fin.last M) := e.monotone (Fin.le_last i')
      omega
    · have hjlt : j < Fin.last (M + 1) := Fin.lt_last_iff_ne_last.mpr hj
      change i.1 < j.1 at hij
      change j.1 < M + 1 at hjlt
      let i' : Fin (M + 1) := ⟨i.1, by omega⟩
      let j' : Fin (M + 1) := ⟨j.1, by omega⟩
      have hi : i = i'.castSucc := by rfl
      have hj' : j = j'.castSucc := by rfl
      rw [hi, hj']
      simp only [qfun, Fin.lastCases_castSucc]
      apply e.strictMono
      simpa [i', j'] using hij
  let q : aux_dyadicChain (M + 1) := ⟨qfun, hqfun⟩
  refine ⟨M + 1, Nat.zero_lt_succ _, hcard.symm, q, ?_⟩
  intro F
  let e' : Fin (M + 1) → kappa := fun i ↦
    ⟨e i, Finset.orderEmbOfFin_mem kappa hcard i⟩
  have he'inj : Function.Injective e' := by
    intro i j hij
    apply e.injective
    exact congrArg Subtype.val hij
  have he'bij : Function.Bijective e' := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨he'inj, ?_⟩
    simp [hcard]
  let equiv : Fin (M + 1) ≃ kappa := Equiv.ofBijective e' he'bij
  calc
    (∑ k ∈ kappa, F k) = ∑ k : kappa, F k := (Finset.sum_coe_sort kappa F).symm
    _ = ∑ j : Fin (M + 1), F (equiv j) := by
      exact (Equiv.sum_comp equiv (fun k : kappa ↦ F k)).symm
    _ = ∑ j : Fin (M + 1), F (q.1 j.castSucc) := by
      apply Finset.sum_congr rfl
      intro j _
      change F (e j) = F (qfun j.castSucc)
      simp [qfun]
end Auto
