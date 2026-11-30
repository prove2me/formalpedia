-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.realise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:22:31.128635+00:00
-- url     : https://prove2.me/submissions/9b5944ce-2895-4c94-bfd5-0144f6888d29

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_01.hex_ec.Thm_Formalism_MainNotions_G_CountingStatementReduction_realW_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {CYb Cde Ck CD Cb Cc : ℝ} (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) (aTop : Fin X.s → ℕ) (aPlus : ℕ)
    (hT : aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA)) (hP : aPlus ∈ X.winA) :
    X.InWinA (realW X.L.TT X.j X.L.a aTop aPlus) := by
  obtain ⟨h0, -, hxa, -, -, -, hb, -, -, -⟩ := hH
  have hY : (1 : ℝ) ≤ X.L.Y := h0.1
  have hk : (0 : ℝ) < X.L.k := by unfold Formalism.MainNotions.ColumnSystems.Loc.k; positivity
  have hq : (0 : ℝ) ≤ (X.L.a : ℝ) / (X.L.k * X.L.Y) := by
    apply div_nonneg (Nat.cast_nonneg _)
    exact (mul_pos hk (by linarith)).le
  have hw : ∀ x ∈ X.winA, (X.L.a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ X.L.a + X.L.a / (X.L.k * X.L.Y) + X.xa := by
    intro x hx
    unfold flipOneThree.Inst.winA at hx
    rw [Finset.mem_Icc] at hx
    refine ⟨by exact_mod_cast hx.1, ?_⟩
    have h1 : (x : ℝ) ≤ (⌊(X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa⌋₊ : ℝ) := by exact_mod_cast hx.2
    exact h1.trans (Nat.floor_le (by positivity))
  refine ⟨fun s _ => ?_, hb⟩
  exact realW_mem X.L.TT X.j X.L.a aTop aPlus
    (fun x => (X.L.a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ X.L.a + X.L.a / (X.L.k * X.L.Y) + X.xa)
    ⟨le_rfl, by linarith⟩ (fun i => hw _ (Fintype.mem_piFinset.1 hT i)) (hw _ hP) s
end Formalism.MainNotions.G.CountingStatementReduction
