-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SzHypOf.exists_continuousLinearMap_tens_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:32:34.143661+00:00
-- url     : https://prove2.me/submissions/aae14e30-2f15-4666-b59c-9becb6240375

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8e.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_deOf_ne
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_4c.hex_bf.Thm_Formalism_MainNotions_BridgeLemma_uOne_last
import Theorems.hex_26.hex_14.Thm_Formalism_MainNotions_BridgeLemma_uOne_one
import Theorems.hex_a5.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_uOne_succ
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_63.hex_34.Thm_Formalism_MainNotions_S_uOne_last
import Theorems.hex_04.hex_dc.Thm_Formalism_MainNotions_S_uOne_succ
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SzHypOf
variable (D : D7) (e : InfinitePlace D.host.E ≃ D.what₂.Tau)
variable {D e}
namespace Formalism.L2.SG.Pf.SzHypOf
theorem _root_.solution (h5 : ∀ (u : D.what₂.Word) τ, ¬ IsTop D τ → uOne D u τ D.R.k = vOne D τ (D.R.k - 1) - 1 / 2)
    (hne : ∀ u u' : D.what₂.Word, u ≠ u' → ∀ τ, uS D u τ ≠ uS D u' τ) {u u' : D.what₂.Word} (huu : u ≠ u')
    (τ : D.what₂.Tau) : ∃ l, 1 ≤ l ∧ l + 2 ≤ D.R.k ∧ Formalism.MainNotions.BridgeLemma.deOf D u l ≠ Formalism.MainNotions.BridgeLemma.deOf D u' l := by
  have hk := Formalism.MainNotions.BridgeLemma.five_le_k D
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (hne u u' huu τ)
  have ha' : uOne D u τ (a.1 + 1) ≠ uOne D u' τ (a.1 + 1) := by
    rw [Formalism.MainNotions.BridgeLemma.uOne_succ D u τ a.1 a.2, Formalism.MainNotions.BridgeLemma.uOne_succ D u' τ a.1 a.2]
    exact ha
  have h0 : a.1 ≠ 0 := by
    intro h
    apply ha'
    rw [h, Formalism.MainNotions.BridgeLemma.uOne_one D u τ, Formalism.MainNotions.BridgeLemma.uOne_one D u' τ]
  have hl : a.1 + 1 ≠ D.R.k := by
    intro h
    apply ha'
    rw [h, Formalism.MainNotions.BridgeLemma.uOne_last D u τ, Formalism.MainNotions.BridgeLemma.uOne_last D u' τ]
  have hak := a.2
  exact ⟨a.1, by omega, by omega,
    Formalism.MainNotions.BridgeLemma.deOf_ne D u u' τ (fun w => h5 w τ) a.1 (by omega) (by omega) ha'⟩
end Formalism.L2.SG.Pf.SzHypOf
