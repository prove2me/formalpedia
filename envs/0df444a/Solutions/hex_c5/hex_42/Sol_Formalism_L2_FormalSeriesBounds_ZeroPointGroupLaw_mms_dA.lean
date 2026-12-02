-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_dA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:16:34.314148+00:00
-- url     : https://prove2.me/submissions/8d2fffb8-00cd-4c18-85cd-d31bf154ba4f

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_6e.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_constant_zero_first_then_zero
import Theorems.hex_fa.hex_e2.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_integral_first_zero_points
import Theorems.hex_65.hex_46.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_const_dF
import Theorems.hex_c1.hex_df.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_mms_dA_M
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_dd.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pderiv
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution (hF : ∀ i, IntS V (G.F i)) (hc : IntS V c) (hlin : ∀ j : Fin dd, V.MM (MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) A))
    (hfe : ∀ μ, V.MM (MvPowerSeries.coeff μ (cobd G.F A - frobTw V.l c))) (i : Fin dd) :
    MMS V (MvPowerSeries.pderiv C ((0 : Fin 1), i) A) := by
  set M : Fin dd → Fin dd → PS C 1 dd := fun j r =>
    ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (MvPowerSeries.pderiv C ((1 : Fin 2), j) (G.F r)) with hMdef
  have hM : ∀ j, MMS V (∑ r, MvPowerSeries.pderiv C ((0 : Fin 1), r) A * M j r) :=
    fun j => mms_dA_M G hc hlin hfe j
  have hMint : ∀ j r, IntS V (M j r) := fun j r =>
    intS_ev constant_zero_first_then_zero integral_first_zero_points (intS_pderiv (hF r) _)
  have hMc : ∀ j r, MvPowerSeries.constantCoeff (M j r) = if j = r then 1 else 0 := fun j r => by
    rw [hMdef]
    simp only
    rw [constantCoeff_ev constant_zero_first_then_zero, const_dF G r j]
  suffices h : ∀ n, ∀ ν : Fin 1 × Fin dd →₀ ℕ, ν.degree = n → ∀ i,
      V.MM (MvPowerSeries.coeff ν (MvPowerSeries.pderiv C ((0 : Fin 1), i) A)) from
    fun ν => h _ ν rfl i
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ν hν i
    have h := hM i ν
    rw [map_sum] at h
    have hsplit : ∀ r, MvPowerSeries.coeff ν (MvPowerSeries.pderiv C ((0 : Fin 1), r) A * M i r) =
        MvPowerSeries.coeff ν (MvPowerSeries.pderiv C ((0 : Fin 1), r) A) * MvPowerSeries.constantCoeff (M i r) +
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal ν).erase (ν, 0),
            MvPowerSeries.coeff p.1 (MvPowerSeries.pderiv C ((0 : Fin 1), r) A) * MvPowerSeries.coeff p.2 (M i r) := by
      intro r
      rw [MvPowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ (show ((ν, 0) : (Fin 1 × Fin dd →₀ ℕ) × (Fin 1 × Fin dd →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal ν from
          Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero ν)),
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hrest : ∀ r, V.MM (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal ν).erase (ν, 0),
        MvPowerSeries.coeff p.1 (MvPowerSeries.pderiv C ((0 : Fin 1), r) A) * MvPowerSeries.coeff p.2 (M i r)) := by
      intro r
      refine mm_sum _ _ fun p hp => ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      have h2 : p.2 ≠ 0 := by
        intro h0
        apply hne
        rw [h0, add_zero] at hmem
        ext <;> simp [hmem, h0]
      have hdeg : p.1.degree < n := by
        have hd := congrArg Finsupp.degree hmem
        rw [map_add] at hd
        have : p.2.degree ≠ 0 := fun h0 => h2 ((Finsupp.degree_eq_zero_iff _).1 h0)
        omega
      exact mm_mul_ge (ih _ hdeg p.1 rfl r) (hMint i r p.2)
    simp only [hsplit, Finset.sum_add_distrib, hMc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h
    have h' := mm_sub h (mm_sum Finset.univ _ fun r _ => hrest r)
    rwa [add_sub_cancel_right] at h'
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
