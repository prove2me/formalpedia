-- Prove2me | Theorems.hex_18.hex_a1.Thm_PositivityTheory_SiegelWeilFormula_TBij_rat_surj
-- name    : PositivityTheory.SiegelWeilFormula.TBij.rat_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:08:59.575254+00:00
-- url     : https://prove2.me/theorems/18a179f4-e6b1-5b99-9cef-efc81bc5342b
-- title:
--   TBij: rat surj
-- statement:
--   The TBij construction uses the rat surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/AlgInjective.lean#L105-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/AlgInjective.lean#L105-L152

import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
import Definitions.hex_89.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_AlgInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open scoped Matrix TensorProduct
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.TBij.rat_surj {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] (bs : Module.Basis (Fin 2) F E)
    (e : Matrix α β (AE F E) ≃ₗ[AF F] (κ → AF F) × (κ → AF F))
    (hr : ∀ x : Matrix α β E, ∃ y z : κ → F, e (incM F x) = ratV y z) (y z : κ → F) :
    ∃ x : Matrix α β E, e (incM F x) = ratV y z := by sorry
