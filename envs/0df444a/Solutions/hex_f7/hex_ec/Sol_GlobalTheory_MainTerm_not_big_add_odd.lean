-- Prove2me | solution 1 for GlobalTheory.MainTerm.not_big_add_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:39.82228+00:00
-- url     : https://prove2.me/submissions/39070ffe-9546-43c3-89cc-241d35a063ce

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_61.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PowerSemilinearRankNullityModMaxIdealStatement
import Definitions.hex_f7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChainStepKernelRankLeModMaxIdealStatement
import Definitions.hex_8c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IndependentModFirstCoeffChainLastStepStatement
import Definitions.hex_6a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingKernelLeOfSaturatedSubmoduleStatement
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsUnimodularMulEqNegOfIndependentModMaximalStatement
import Definitions.hex_16.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffLeafGaugeSubMainTermEqZeroOnFirstAxisStatement
import Definitions.hex_5d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LeafCoordinateWeightNonnegOfAdaptedChainDataStatement
import Definitions.hex_4b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ZetaSeriesLeafMainTermCurveSystemStatement
import Definitions.hex_58.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightGaugeSubMainTermLeafStatement
import Definitions.hex_14.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeSubMainTermIntegralLowBidegreeStatement
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowDataAdaptedChainDataStatement
import Definitions.hex_f0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowDataMainTermNormalFormAndLevelOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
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
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
open Formalism.BaseCaseIdentities (Data Kn s0)
noncomputable section
open GlobalTheory GlobalTheory.MainTerm
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
namespace GlobalTheory.MainTerm
theorem _root_.solution (X : RowData C V d I J) (hA : X.Alt) (g : Fin 2) (a : ZMod d)
    (hb : X.big g a) {i : ℕ} (hi : Odd i) : ¬ X.big g (a + (i : ZMod d)) := by
  have hpar : Even (a + (i : ZMod d)).val ↔ ¬ Even a.val := by
    obtain ⟨e, he⟩ := hA.1
    have h2 : 2 ∣ d := ⟨e, by omega⟩
    have h3 : (a + (i : ZMod d)).val % 2 = (a.val + i) % 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2, Nat.add_mod,
        Nat.mod_mod_of_dvd _ h2, ← Nat.add_mod]
    obtain ⟨k, rfl⟩ := hi
    simp only [Nat.even_iff]
    omega
  have h1 : ∀ b, X.big 1 b ↔ ¬ X.big 0 b := fun b => by simpa using X.big_compl 0 b
  have hg : g = 0 ∨ g = 1 := by omega
  rcases hg with rfl | rfl
  · rw [hA.2, hpar, not_not]; exact (hA.2 a).1 hb
  · rw [h1, not_not, hA.2, hpar, ← hA.2]; exact (h1 a).1 hb
end GlobalTheory.MainTerm
