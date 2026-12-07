-- Prove2me | Theorems.hex_06.hex_7a.Thm_GlobalTheory_LeviGramDual_one_by_one
-- name    : GlobalTheory.LeviGramDual.one_by_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:57.974415+00:00
-- url     : https://prove2.me/theorems/067a9d06-72e7-5e40-80f3-c29001e4515d
-- title:
--   Levi Gram Dual: one by one
-- statement:
--   The Levi Gram Dual construction uses the one by one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L34-L38

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]

theorem GlobalTheory.LeviGramDual.one_by_one {ι : Type} [Fintype ι] [DecidableEq ι] [Subsingleton ι] (g : GL ι R) (x y z w : ι) :
    (g : Matrix ι ι R) x y * ((g⁻¹ : GL ι R) : Matrix ι ι R) z w = 1 := by sorry
