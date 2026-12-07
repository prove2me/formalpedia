-- Prove2me | Theorems.hex_15.hex_07.Thm_GlobalTheory_LeviGramDual_sum3
-- name    : GlobalTheory.LeviGramDual.sum3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:42.203315+00:00
-- url     : https://prove2.me/theorems/1507209f-8bd7-5fd3-b858-c56e33e131e0
-- title:
--   Levi Gram Dual: sum3
-- statement:
--   The Levi Gram Dual construction uses the sum3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L90-L92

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

theorem GlobalTheory.LeviGramDual.sum3 {M : Type} [AddCommMonoid M] {m : ℕ} (f : Ix m → M) :
    ∑ p, f p = ∑ y : Fin (blk3 m 0), f ⟨0, y⟩ + ∑ y : Fin (blk3 m 1), f ⟨1, y⟩ + ∑ y : Fin (blk3 m 2), f ⟨2, y⟩ := by sorry
