-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierT.onCut_cfg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:46:57.67177+00:00
-- url     : https://prove2.me/submissions/d9e91909-bedd-4d8a-b532-8c23521d25a8

import Mathlib
import Definitions.hex_17.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOf
import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_05.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTIn
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierT
open Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.BaseOf Formalism.L2.SG.Pf.Built
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) {θ : ℝ} (C : Formalism.L2.SG.LocWSOf.Choice X θ)
namespace Formalism.L2.SG.Pf.CarrierT
theorem _root_.solution (c : Formalism.FourierDecayAlt.Sz.Cfg) (de de' : ℕ → ℝ) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l + 2 ≤ c.k)
    (hw : de l = 0 ∨ de l = 1) (hw' : de' l = 0 ∨ de' l = 1) (hne : de l ≠ de' l) (_hD : 3 ≤ c.Del) (Y : ℝ)
    (hY : Y ∈ Set.Icc (5 / 2 - c.v l) (c.Del / 2 - c.v l)) :
    Formalism.FourierDecayAlt.I.OnCut (c.u de) (c.u de') (l + 1) Y := by
  have h1 : l + 1 ≠ 1 := by omega
  have h2 : l + 1 ≠ c.k := by omega
  have hu : ∀ d : ℕ → ℝ, c.u d (l + 1) = c.v l - 1 / 2 - d l * c.Del := by
    intro d
    unfold Formalism.FourierDecayAlt.Sz.Cfg.u
    rw [if_neg h1, if_neg h2, Nat.add_sub_cancel]
  unfold Formalism.FourierDecayAlt.I.OnCut
  rw [hu, hu]
  obtain ⟨hY1, hY2⟩ := hY
  rcases hw with h | h <;> rcases hw' with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · right
    rw [h, h']
    constructor <;> linarith
  · left
    rw [h, h']
    constructor <;> linarith
  · exact absurd (h.trans h'.symm) hne
end Formalism.L2.SG.Pf.CarrierT
