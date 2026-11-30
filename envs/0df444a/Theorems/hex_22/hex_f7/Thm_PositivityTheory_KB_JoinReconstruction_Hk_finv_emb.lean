-- Prove2me | Theorems.hex_22.hex_f7.Thm_PositivityTheory_KB_JoinReconstruction_Hk_finv_emb
-- name    : PositivityTheory.KB.JoinReconstruction.Hk_finv_emb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:30.191129+00:00
-- url     : https://prove2.me/theorems/22f741ed-fa41-5e61-90f1-bbd3894660e6
-- title:
--   Join Reconstruction: Hk finv emb
-- statement:
--   The Join Reconstruction construction uses the Hk finv emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/Lemmas.lean#L139-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/Lemmas.lean#L139-L186

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.JoinReconstruction.Hk_finv_emb {k : ℕ} (q : GK L N) {ω : Form (HS L N) k} (hω : ∀ γ, FInv ω (emb L N γ)) (γ : Gm L N) :
    FInv (Hk q ω) (emb L N γ) := by sorry
