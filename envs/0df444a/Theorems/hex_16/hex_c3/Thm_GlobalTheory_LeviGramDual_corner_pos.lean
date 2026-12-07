-- Prove2me | Theorems.hex_16.hex_c3.Thm_GlobalTheory_LeviGramDual_corner_pos
-- name    : GlobalTheory.LeviGramDual.corner_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:48.684799+00:00
-- url     : https://prove2.me/theorems/16c35649-5396-5410-948f-dba329fb080b
-- title:
--   Levi Gram Dual: corner pos
-- statement:
--   The Levi Gram Dual construction uses the corner pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L94-L97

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
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]

theorem GlobalTheory.LeviGramDual.corner_pos {ι : Type} [Fintype ι] [DecidableEq ι] [Subsingleton ι] (g : GL ι R) (i j : ι) :
    ∑ x, (∑ k, (g : Matrix ι ι R)ᵀ i k) * ((g⁻¹ : GL ι R) : Matrix ι ι R) x j = 1 := by sorry
