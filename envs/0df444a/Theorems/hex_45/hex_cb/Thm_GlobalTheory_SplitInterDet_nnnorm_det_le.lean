-- Prove2me | Theorems.hex_45.hex_cb.Thm_GlobalTheory_SplitInterDet_nnnorm_det_le
-- name    : GlobalTheory.SplitInterDet.nnnorm_det_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:17:53.404305+00:00
-- url     : https://prove2.me/theorems/45cb811e-cea1-5683-863d-24bca58e79e6
-- title:
--   Split Inter Det: nnnorm det le
-- statement:
--   The Split Inter Det construction uses the nnnorm det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoublingNormDetSplitPlaceLatticeIntersection.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoublingNormDetSplitPlaceLatticeIntersection.lean#L23-L29

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitInterDet
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.SplitInterDet.nnnorm_det_le {M : Matrix (Fin n) (Fin n) (Fv F v)} (hM : ∀ i j, M i j ∈ v.adicCompletionIntegers F) :
    ‖M.det‖₊ ≤ 1 := by sorry
