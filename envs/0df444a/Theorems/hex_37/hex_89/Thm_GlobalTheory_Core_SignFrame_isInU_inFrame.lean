-- Prove2me | Theorems.hex_37.hex_89.Thm_GlobalTheory_Core_SignFrame_isInU_inFrame
-- name    : GlobalTheory.Core.SignFrame.isInU_inFrame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:03:24.834532+00:00
-- url     : https://prove2.me/theorems/3789b8a3-7105-5d4a-a370-1d73dbd45051
-- title:
--   Sign Frame: is In U in Frame
-- statement:
--   The Sign Frame construction uses the is In U in Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignFrameInUnitary.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignFrameInUnitary.lean#L10-L38

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Definitions.hex_32.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameInUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.SignFrame

theorem GlobalTheory.Core.SignFrame.isInU_inFrame : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (w : InfinitePlace F)
    (τ : EmbOver E w) (ε : Fin n → Bool) (b : GL (Fin n) (w.Completion ⊗[F] E)), IsSignFrame σ J ε b →
    ∀ g : GArch σ J w, IsInU ε (inFrame σ J τ b g) := by sorry
