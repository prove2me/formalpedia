-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SoCoinvNarrow.soCoinv_of_narrow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:38:49.872277+00:00
-- url     : https://prove2.me/submissions/abe8937d-5a99-46aa-9422-5815c14f541f

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_bf.hex_a4.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_TopOfMap
import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SoCoinvOfNarrow
import Theorems.hex_6d.hex_77.Thm_GlobalTheory_CompanionTheory_SoCoinvNarrow_soCoinv_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_31.hex_41.Thm_PositivityTheory_KCo_dictionary_statement
import Theorems.hex_14.hex_3b.Thm_PositivityTheory_KCo_soCoinv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SoCoinvNarrow
open PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep GlobalTheory.SmGL
namespace GlobalTheory.CompanionTheory.SoCoinvNarrow
theorem _root_.solution :
    (∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b : ℕ)
      (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → IsUnitaryChar χ₁ → IsUnitaryChar χ₂ →
      (a ≠ b ∨ χ₁ ≠ χ₂) → (prod₂ (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).IsIrreducible) →
    GlobalTheory.ThK.KFin → PositivityTheory.ThKF.SoCoinv :=
  fun NB hK => soCoinv_of NB dictionary_statement hK
end GlobalTheory.CompanionTheory.SoCoinvNarrow
