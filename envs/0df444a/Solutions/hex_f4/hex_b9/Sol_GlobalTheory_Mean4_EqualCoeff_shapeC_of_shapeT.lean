-- Prove2me | solution 1 for GlobalTheory.Mean4.EqualCoeff.shapeC_of_shapeT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:19:42.973287+00:00
-- url     : https://prove2.me/submissions/c2d87c89-d92c-43e1-8314-2dee888107ca

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant
import Definitions.hex_ba.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabelling
import Theorems.hex_1e.hex_82.Thm_GlobalTheory_Mean4_EqualCoeff_average

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.EqualCoeff
namespace GlobalTheory.Mean4.EqualCoeff
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), 0 < Y.vol → Relabel Φ → FlagHt D.what₂.Tau Y.N hh → ShapeT Φ hh → ShapeC Φ hh := by
  intro D Y Φ hh _ hrel hfl hT
  obtain ⟨C, B₁, hT⟩ := hT
  refine ⟨C, max B₁ 2, fun B hB => ?_⟩
  obtain ⟨al, be, E, hE, hc, h⟩ := hT B (le_trans (le_max_left _ _) hB)
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hB
  have : MulAction.IsPretransitive (stab Φ (fun B : ℝ => 2 ≤ B)) D.what₂.Tau := ⟨fun τ τ' => by
    obtain ⟨σ, h1, h2⟩ := hrel τ τ'
    exact ⟨⟨σ, h2⟩, h1⟩⟩
  exact average Y.j (dimY Y + 1) (stab Φ (fun B : ℝ => 2 ≤ B)) (Φ B) hh Y.vol ((dimY Y : ℝ) + 1) _
    (fun σ hσ F _ => hσ B hB2 F) (fun σ _ F hF => hfl.2.2.2 σ F hF) al be E hE hc h
end GlobalTheory.Mean4.EqualCoeff
