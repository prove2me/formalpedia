-- Prove2me | Theorems.hex_47.hex_41.Thm_GlobalTheory_SplitInterDet_nnnorm_det_eq_one
-- name    : GlobalTheory.SplitInterDet.nnnorm_det_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:15:16.911518+00:00
-- url     : https://prove2.me/theorems/47411502-151c-5e5c-9838-3ea7e712817a
-- title:
--   Split Inter Det: nnnorm det eq one
-- statement:
--   The Split Inter Det construction uses the nnnorm det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoublingNormDetSplitPlaceLatticeIntersection.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoublingNormDetSplitPlaceLatticeIntersection.lean#L31-L42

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

theorem GlobalTheory.SplitInterDet.nnnorm_det_eq_one {k : GL (Fin n) (Fv F v)}
    (hk : k ∈ GLint (Fin n) (v.adicCompletionIntegers F).toSubring) : ‖k.1.det‖₊ = 1 := by sorry
