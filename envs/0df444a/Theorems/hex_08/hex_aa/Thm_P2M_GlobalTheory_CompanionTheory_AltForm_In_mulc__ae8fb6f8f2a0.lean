-- Prove2me | Theorems.hex_08.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
-- name    : P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:15:33.614402+00:00
-- url     : https://prove2.me/theorems/08aa3d2d-51ad-5fbb-a280-7ef635b6eb20
-- title:
--   P2 M Global Theory Companion Theory Alt Form In mulc  ae8fb6f8f2a0: P2 M Global Theory Companion Theory Alt Form In mulc  ae8fb6f8f2a0
-- statement:
--   The P2 M Global Theory Companion Theory Alt Form In mulc  ae8fb6f8f2a0 construction uses the P2 M Global Theory Companion Theory Alt Form In mulc  ae8fb6f8f2a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L162-L164

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}

theorem P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0 (hF : IsFil Φ Fil) {p q n a b c : ℕ} (h : p + q = n) {f : Co Φ.A p} {g : Co Φ.A q}
    (hf : In (Fil a) f) (hg : In (Fil b) g) (hc : a + b = c) : In (Fil c) (cp h f g) := by sorry

alias «GlobalTheory».«CompanionTheory».«AltForm».«In».«mulc'» := P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
