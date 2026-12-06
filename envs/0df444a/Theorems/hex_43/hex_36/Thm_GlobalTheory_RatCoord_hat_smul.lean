-- Prove2me | Theorems.hex_43.hex_36.Thm_GlobalTheory_RatCoord_hat_smul
-- name    : GlobalTheory.RatCoord.hat_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:47:09.460009+00:00
-- url     : https://prove2.me/theorems/4336c257-3965-59b2-b44d-e60f2e4c54ed
-- title:
--   Rat Coord: hat smul
-- statement:
--   The Rat Coord construction uses the hat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticModelRationalCoordinates.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticModelRationalCoordinates.lean#L31-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticModelRationalCoordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.RatCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RatCoord.hat_smul {κ : Type} (c : F) (w : (κ → F) × (κ → F)) :
    hat (c • w) = algebraMap F (AF F) c • hat w := by sorry
