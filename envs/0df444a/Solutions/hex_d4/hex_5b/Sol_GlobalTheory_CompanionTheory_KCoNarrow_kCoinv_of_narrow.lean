-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KCoNarrow.kCoinv_of_narrow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:16:01.194766+00:00
-- url     : https://prove2.me/submissions/d342ca0b-f770-48c9-901d-a22108ba0c06

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_7a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KCoinvOfNarrow
import Theorems.hex_7e.hex_4f.Thm_GlobalTheory_CompanionTheory_KCoNarrow_irrSt_narrow
import Theorems.hex_97.hex_be.Thm_GlobalTheory_CompanionTheory_KCoNarrow_kCoinv_of_ne
import Theorems.hex_6d.hex_81.Thm_PositivityTheory_KCo_good_split_of_cm
import Theorems.hex_fe.hex_dc.Thm_PositivityTheory_KCo_nu_statement
import Theorems.hex_7b.hex_6c.Thm_PositivityTheory_KCo_so_statement
import Theorems.hex_ec.hex_5a.Thm_PositivityTheory_KCo_surjectivity_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KCoNarrow
open GlobalTheory.PRep GlobalTheory.SmGL
namespace GlobalTheory.CompanionTheory.KCoNarrow
theorem _root_.solution : (∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a b : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → IsUnitaryChar χ₁ → IsUnitaryChar χ₂ →
    (a ≠ b ∨ χ₁ ≠ χ₂) → (prod₂ (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).IsIrreducible) →
    PositivityTheory.KCo.DictSt → GlobalTheory.ThK.KCoinv := fun NB hD =>
  kCoinv_of_ne PositivityTheory.KCo.surjectivity_statement (irrSt_narrow NB) hD PositivityTheory.KCo.nu_statement PositivityTheory.KCo.so_statement
    PositivityTheory.KCo.good_split_of_cm
end GlobalTheory.CompanionTheory.KCoNarrow
