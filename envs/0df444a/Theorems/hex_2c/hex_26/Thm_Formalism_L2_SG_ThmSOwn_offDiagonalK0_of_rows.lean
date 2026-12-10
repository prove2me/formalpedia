-- Prove2me | Theorems.hex_2c.hex_26.Thm_Formalism_L2_SG_ThmSOwn_offDiagonalK0_of_rows
-- name    : Formalism.L2.SG.ThmSOwn.offDiagonalK0_of_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T01:07:11.377729+00:00
-- url     : https://prove2.me/theorems/2c26b0ea-8854-5a70-a9ac-92e8b380123e
-- title:
--   Thm SOwn: off Diagonal K0 of rows
-- statement:
--   The Thm SOwn construction uses the off Diagonal K0 of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LinkSFinalP.lean#L58-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LinkSFinalP.lean#L58-L114

import Mathlib
import Definitions.hex_25.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSPos
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_ea.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThresholdLevels
import Definitions.hex_92.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinalP
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_58.hex_ce.Thm_Formalism_MainNotions_LevelRaisingOperators_RulesOpen_hyp
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2 Formalism.L2.SG.RowsConc
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (C0 : ℝ)

theorem Formalism.L2.SG.ThmSOwn.offDiagonalK0_of_rows (hT : TheoremSDistinctWords) (h1 : 1 ≤ C0) {𝒞 : FamClass} (sel : SSel 𝒞)
    (hOK : Closed 𝒞 fun Fm _ => ∀ hc : 𝒞 Fm, SelOK C0 Fm (sel Fm hc))
    (hSz : SizesRowS C0 𝒞 sel) (aF : List ℝ → ℝ)
    (hA : Closed 𝒞 fun Fm _ => 1 ≤ aF Fm.cOut ∧ OwnEv Fm fun C' Cl x i =>
      AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu → Formalism.MainNotions.Sizes3b (Fm.D x i) (aF Fm.cOut))
    (hLp : LoopRowS C0 𝒞 sel) (hAbs : AbsConvTied) :
    Closed 𝒞 fun Fm _ => ∀ hc : 𝒞 Fm, TheoremSSelected Fm C0 (sel Fm hc) := by sorry
