-- Prove2me | solution 1 for GlobalTheory.RowVal.MapSumDiagonal.diagonal_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:59:36.728341+00:00
-- url     : https://prove2.me/submissions/45ab5994-f302-4e28-9c1e-3700e3adfa93

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_50.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeBiadditiveSymmAdjointIntegralEnd
import Definitions.hex_68.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DiagonalSplit
import Theorems.hex_31.hex_94.Thm_GlobalTheory_RowVal_MapSumDiagonal_split_abstract
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_8b.hex_56.Thm_GlobalTheory_RowVal_EndCalc_end_calc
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
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowVal GlobalTheory.RowVal.MapSumDiagonal
namespace GlobalTheory.RowVal.MapSumDiagonal
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (d : ℕ) (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] [DecidableEq κ] (X : RawChart C d I κ), RLaw X V → ∀ (Orb : Type) [Fintype Orb] (π : Orb → Fin 2 → Matrix κ κ C) (W W' : Matrix κ κ C), (∀ o g, IntEnd X V (π o g)) → IsEnd X V W W' → W + W' = 1 → (∀ o g o' g', ¬ (o = o' ∧ g' = 1 - g) → hEnd X (π o g) (W * π o' g') ∈ logInt V κ) → (∑ o, hEnd X (π o 0) (π o 1)) - hEnd X (∑ o, ∑ g, π o g) (W * ∑ o, ∑ g, π o g) ∈ logInt V κ := by
  intro C _ _ V d I _ κ _ _ X hR Orb _ π W W' hπ hE hWW horth
  obtain ⟨P0, Padd, Pmul, h0, hadd, hs, hadj⟩ := GlobalTheory.RowVal.EndCalc.end_calc C V d I κ X hR
  let q := QuotientAddGroup.mk' (logInt V κ)
  have hq : ∀ a, q a = 0 ↔ a ∈ logInt V κ := fun a => QuotientAddGroup.eq_zero_iff a
  have key := split_abstract (IntEnd X V) (fun a b => q (hEnd X a b)) P0 Padd Pmul
    (fun a => ⟨by simp only [(h0 a).1, map_zero], by simp only [(h0 a).2, map_zero]⟩)
    (fun a a' b ha ha' hb => by
      have := (hq _).2 (hadd a a' b ha ha' hb).1
      rw [map_sub, map_add, sub_eq_zero] at this
      exact this.symm)
    (fun a a' b ha ha' hb => by
      have := (hq _).2 (hadd a a' b ha ha' hb).2
      rw [map_sub, map_add, sub_eq_zero] at this
      exact this.symm)
    (fun a b ha hb => by
      have := (hq _).2 (hs a b ha hb)
      rwa [map_sub, sub_eq_zero] at this)
    W W' hE.1 hE.2.1
    (fun a b ha hb => by
      have := (hq _).2 (hadj W W' a b hE ha hb)
      rwa [map_sub, sub_eq_zero] at this)
    hWW π hπ (fun o g o' g' hn => (hq _).2 (horth o g o' g' hn))
  rw [← hq, map_sub, map_sum, sub_eq_zero]
  exact key
end GlobalTheory.RowVal.MapSumDiagonal
