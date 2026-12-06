-- Prove2me | solution 1 for GlobalTheory.CharValCompare.typings_agree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:37.646863+00:00
-- url     : https://prove2.me/submissions/3d7981d4-2fc2-49ce-9985-09423defe180

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_a4.hex_40.Thm_GlobalTheory_CharValCompare_charValAtT_iff
import Theorems.hex_b0.hex_9f.Thm_GlobalTheory_CharValCompare_partA_iff
import Theorems.hex_3a.hex_a5.Thm_GlobalTheory_CharValCompare_partB_iff
import Theorems.hex_3c.hex_12.Thm_GlobalTheory_CharValCompare_partC_iff
import Theorems.hex_f0.hex_a9.Thm_GlobalTheory_CharValCompare_partD_iff
import Theorems.hex_91.hex_53.Thm_GlobalTheory_CharValCompare_unram_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
theorem solution :
    (∀ (Z : Dat) (D : D7) (s : Seam D Z.X) (χ : TaylorLogMetric.IdE D → ℂ) (u : Z.Pr.Word), Z.Ok → s.Ok → TaylorLogMetric.IsChi D χ → CharacterValuation.ChiInK s χ →
      (CharacterValuation.PartA Z s χ u ↔ ScalarCharacterTwist.PartA s χ u) ∧
      ∀ (sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)) (S : Set ℕ) (mu : Tup Z.X.F Z.X.E Z.X.K S)
        (cst : LocCst Z.X (rowSG Z.Pr sel mu)),
        ((CharacterValuation.UnramOver (mu : Chr Z.X.F Z.X.E Z.X.K) (Z.Pr.T u) ∧ ∀ k, CharacterValuation.UnramOver (mu : Chr Z.X.F Z.X.E Z.X.K) (Z.Pr.g k)) ↔
          ScalarCharacterTwist.UnrTG mu u) ∧
        ((∀ w : HeightOneSpectrum (𝓞 Z.X.K), ((Z.Pr.T u : ℕ) : 𝓞 Z.X.K) ∈ w.asIdeal →
          CharacterValuation.PartBChi Z s χ u w ∧ ∀ i : Fin Z.R.m, CharacterValuation.PartBMu Z s χ sel mu cst u w i.1) ↔
          ScalarCharacterTwist.PartB s χ sel mu cst u ∧ ScalarCharacterTwist.PartBStd s χ sel mu cst u) ∧
        ((∀ w : HeightOneSpectrum (𝓞 Z.X.K), ((Z.Pr.T u : ℕ) : 𝓞 Z.X.K) ∈ w.asIdeal →
          ∀ i : Fin Z.R.m, CharacterValuation.PartC Z s χ sel mu cst u w i) ↔ ScalarCharacterTwist.PartC s χ sel mu cst u) ∧
        ((∀ i : Fin Z.R.m, CharacterValuation.PartD Z s χ sel mu cst i.1) ↔ ScalarCharacterTwist.PartD s χ sel mu cst)) ∧
    (CharacterValuation.CharValAtT ↔ CharValuationsInK) ∧ (ScalarCharacterTwist.CharValuations → CharacterValuation.CharValAtT) := by
  exact ⟨fun _ _ _ _ u hZ hs hχ hK => ⟨partA_iff hZ hs hχ hK u, fun _ _ _ _ =>
      ⟨unram_iff u, partB_iff hZ hs hK u, partC_iff hZ hs hχ hK u, partD_iff hs hχ hK⟩⟩,
    charValAtT_iff, fun h => charValAtT_iff.2 fun Z hZ D s hs hσ χ hχ _ => h Z hZ D s hs hσ χ hχ⟩
