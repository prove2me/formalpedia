-- Prove2me | Theorems.hex_09.hex_c3.Thm_GlobalTheory_CompanionTheory_OmBridge_formCoch_smul
-- name    : GlobalTheory.CompanionTheory.OmBridge.formCoch_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:26.981211+00:00
-- url     : https://prove2.me/theorems/09c3d86b-b87e-54c6-b57c-4b46ae70311f
-- title:
--   Om Bridge: form Coch smul
-- statement:
--   The Om Bridge construction uses the form Coch smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormsToCechSmul.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormsToCechSmul.lean#L36-L48

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_d4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmBridge
open GlobalTheory.HodgeCoh GlobalTheory.CechDR
variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
variable {ι : Type} (U : ι → X.Opens) (a : ℕ)

theorem GlobalTheory.CompanionTheory.OmBridge.formCoch_smul (n : ℕ) (r : K) (c : (Glob.formCos q U a).X n) :
    letI := algΓ q
    formCoch q U a n (r • c) =
      push U (smulAbRingHom (Omega q a) (algebraMap K Γ(X, ⊤) r)).hom n (formCoch q U a n c) := by sorry
