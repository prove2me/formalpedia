-- Prove2me | Theorems.hex_3f.hex_9a.Thm_CrystallineSemistableComparison_Om_GlobPf2_tH_bij
-- name    : CrystallineSemistableComparison.Om.GlobPf2.tH_bij
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:42:08.424964+00:00
-- url     : https://prove2.me/theorems/3f9ad097-abb3-5228-bd41-1a7e232e62f9
-- title:
--   Glob Pf2: t H bij
-- statement:
--   The Glob Pf2 construction uses the t H bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/GlobalDifferentialForms/HodgeCechComparison.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/GlobalDifferentialForms/HodgeCechComparison.lean#L36-L39

import Mathlib
import Definitions.hex_17.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_RowSurjZ
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_5e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechHodgeDegenerationNaturalStatement
import Definitions.hex_2f.hex_15.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_AffineOpenCaps_GlobTerm
import Definitions.hex_31.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackCoverStarCompatStatement
import Definitions.hex_c4.hex_2d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_HodgeCechComparison
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.GlobPf2
variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (U : Cov q) (a : ℕ)
  (t : ∀ n (i : Fin (n + 1) → U.ι), HU (Fk q U a) (capT (Vk q U a) i) a ≃ₗ[K] OmU q (capO U.U i) a)

theorem CrystallineSemistableComparison.Om.GlobPf2.tH_bij (ht) (n : ℕ) : Function.Bijective ((tH q U a t ht).f n) := by sorry
