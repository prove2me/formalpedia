-- Prove2me | Theorems.hex_28.hex_5e.Thm_GlobalTheory_SiegelConvRat_diagonalEmbedding_add
-- name    : GlobalTheory.SiegelConvRat.diagonalEmbedding_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:14.964353+00:00
-- url     : https://prove2.me/theorems/285e4d9f-38bf-5c1c-bc5a-b1ae421b8e23
-- title:
--   Siegel Conv Rat: diagonal Embedding add
-- statement:
--   The Siegel Conv Rat construction uses the diagonal Embedding add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxModelCoordinates.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxModelCoordinates.lean#L17-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_be.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxModelCoordinates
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
noncomputable section
open GlobalTheory GlobalTheory.SiegelConvRat
open GlobalTheory.SiegelConv

theorem GlobalTheory.SiegelConvRat.diagonalEmbedding_add {F : Type} [Field F] [NumberField F] {κ : Type} (p q : (κ → F) × (κ → F)) :
    ratP (p + q) = ratP p + ratP q := by sorry
