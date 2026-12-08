-- Prove2me | Theorems.hex_12.hex_e4.Thm_PositivityTheory_SiegelWeilFormula_TBij_om_eq
-- name    : PositivityTheory.SiegelWeilFormula.TBij.om_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:10:42.824921+00:00
-- url     : https://prove2.me/theorems/12e4aeba-43e7-5292-a996-5eb01b208f8c
-- title:
--   TBij: om eq
-- statement:
--   The TBij construction uses the om eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/AlgInjective.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/AlgInjective.lean#L20-L25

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

theorem PositivityTheory.SiegelWeilFormula.TBij.om_eq {R κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ] (u u' : (κ → R) × (κ → R)) :
    om u u' = Sum.elim u.1 u.2 ⬝ᵥ (jj κ R *ᵥ Sum.elim u'.1 u'.2) := by sorry
