-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_geoNum_eq_zero_5dfafd3786fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:31:55.314795+00:00
-- url     : https://prove2.me/submissions/e8db5750-80c9-47db-8633-c769e5fd5863

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_d9.hex_41.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_divSupp_first_eq_empty_cf71cf034a0f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution {F F' : HermLattice K i} (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {E : Ideal (MRing (stackedBlocks T))}
    (hE : stackedBase b' a ≤ E) :
    ∀ (n : ℕ) (V : Ideal (MRing (stackedBlocks T))) (d : Fin n → Unit ⊕ Unit → ℤ), E ≤ V →
      (∃ j, d j (Sum.inr ()) = 0) → geoNum n V d = 0 := by
  intro n
  induction n with
  | zero => rintro V d - ⟨j, -⟩; exact j.elim0
  | succ n ih =>
    rintro V d hEV ⟨j, hj⟩
    rw [geoNum]
    split_ifs with h
    · rw [Fintype.sum_sum_type]
      have h1 : ∀ u : Unit, divSupp V (X ⟨Sum.inl u, (h (Sum.inl u)).choose⟩ : MRing (stackedBlocks T)) = ∅ := by
        rintro ⟨⟩
        exact divSupp_first_eq_empty hlt hcov hab (le_trans hE hEV) (h (Sum.inl ())).choose_spec
      rw [Finset.sum_eq_zero (fun u _ => by rw [h1 u, finsum_mem_empty, mul_zero]), zero_add]
      refine Finset.sum_eq_zero fun u _ => ?_
      obtain ⟨⟩ := u
      by_cases hl : d (Fin.last n) (Sum.inr ()) = 0
      · rw [hl, zero_mul]
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (fun e => hl (e ▸ hj))
        refine mul_eq_zero_of_right _ (finsum_mem_of_eqOn_zero fun W hW => ?_)
        have hVW : V ≤ W := le_trans le_sup_left hW.1.1.2
        rw [ih W (Fin.init d) (le_trans hEV hVW) ⟨j', by rw [Fin.init]; exact hj⟩, mul_zero]
        rfl
    · rfl
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
