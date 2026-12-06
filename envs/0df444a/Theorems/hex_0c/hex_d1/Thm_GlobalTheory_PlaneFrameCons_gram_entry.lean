-- Prove2me | Theorems.hex_0c.hex_d1.Thm_GlobalTheory_PlaneFrameCons_gram_entry
-- name    : GlobalTheory.PlaneFrameCons.gram_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:24:23.257351+00:00
-- url     : https://prove2.me/theorems/0cd16591-39d5-57f0-9c60-4830652de72d
-- title:
--   Plane Frame Cons: gram entry
-- statement:
--   The Plane Frame Cons construction uses the gram entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneOrthogonalGramRestriction.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneOrthogonalGramRestriction.lean#L19-L24

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_9a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsWittFrameExtend
import Definitions.hex_1c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestriction
import Theorems.hex_ee.hex_26.Thm_GlobalTheory_VolHeckeCompare_gram_entry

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.PlaneFrameCons
open Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.PlaneFrameCons.gram_entry {n r s : ℕ} (σ : E →ₐ[F] E) (M : Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n) (Fin r) E)
    (B : Matrix (Fin n) (Fin s) E) (i : Fin r) (j : Fin s) :
    (cT (σ : E →+* E) A * M * B) i j = hE σ M (fun k => A k i) (fun k => B k j) := by sorry
