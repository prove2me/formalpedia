-- Prove2me | Theorems.hex_22.hex_df.Thm_PositivityTheory_SiegelWeilFormula_TBij_card_eq
-- name    : PositivityTheory.SiegelWeilFormula.TBij.card_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:09:54.553616+00:00
-- url     : https://prove2.me/theorems/22df6a57-611e-596f-a6c2-c8a8e3f86316
-- title:
--   TBij: card eq
-- statement:
--   The TBij construction uses the card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/AlgInjective.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/AlgInjective.lean#L91-L97

import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
import Definitions.hex_89.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_AlgInjective
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_1f.hex_1e.Thm_GlobalTheory_LatPair_Red_card_eq
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_SignedHC_StrictInterlace_card_eq
import Theorems.hex_d7.hex_fb.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_card_eq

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

theorem PositivityTheory.SiegelWeilFormula.TBij.card_eq {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] (bs : Module.Basis (Fin 2) F E)
    (e : Matrix α β (AE F E) ≃ₗ[AF F] (κ → AF F) × (κ → AF F)) :
    Fintype.card κ = Fintype.card α * Fintype.card β := by sorry
