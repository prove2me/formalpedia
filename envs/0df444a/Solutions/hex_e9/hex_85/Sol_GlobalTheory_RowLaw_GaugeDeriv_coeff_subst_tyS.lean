-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.coeff_subst_tyS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T05:39:41.28379+00:00
-- url     : https://prove2.me/submissions/c8fd1be0-1d93-4684-b26e-571958cbd5ef

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_04.hex_93.Thm_GlobalTheory_RowLaw_GaugeDeriv_coeff_psubst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_33.hex_03.Thm_Formalism_L2_FormalSeriesBounds_coeff_tyS_of_ne
import Theorems.hex_ac.hex_48.Thm_Formalism_L2_FormalSeriesBounds_coeff_tyS_pow
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GaugeDeriv
variable {C : Type} [Field C] {V : VF C} {σ τ υ : Type}
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {Y : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution {l : ℕ} (hl : 2 ≤ l) {a : MvPowerSeries τ C} (ha : constantCoeff a = 0) (x : ℕ → C)
    (μ : τ →₀ ℕ) : coeff μ (subst (fun _ : Unit => a) (tyS l x)) =
      ∑ s ∈ Finset.range (μ.degree + 1), x s * coeff μ (a ^ (l ^ s)) := by
  rw [coeff_psubst ha]
  have h1 : ∀ n ∈ Finset.range (μ.degree + 1), PowerSeries.coeff n (tyS l x) * coeff μ (a ^ n) =
      ∑ s ∈ Finset.range (μ.degree + 1), if l ^ s = n then x s * coeff μ (a ^ (l ^ s)) else 0 := by
    intro n hn
    by_cases h : ∃ s, l ^ s = n
    · obtain ⟨s, rfl⟩ := h
      rw [coeff_tyS_pow hl, Finset.sum_eq_single s, if_pos rfl]
      · intro s' _ hs'
        exact if_neg fun h => hs' (Nat.pow_right_injective hl h)
      · intro hs
        exfalso
        apply hs
        have : s < l ^ s := Nat.lt_pow_self (by omega)
        rw [Finset.mem_range] at hn ⊢
        omega
    · push Not at h
      rw [coeff_tyS_of_ne x n h, zero_mul, Finset.sum_eq_zero fun s _ => if_neg (h s)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [coeff_of_lt_order, mul_zero]
    refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero _ ha)
    rw [Finset.mem_range] at h
    exact_mod_cast (by omega : μ.degree < l ^ s)
end GlobalTheory.RowLaw.GaugeDeriv
