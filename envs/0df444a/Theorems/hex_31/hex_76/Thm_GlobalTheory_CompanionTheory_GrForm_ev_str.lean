-- Prove2me | Theorems.hex_31.hex_76.Thm_GlobalTheory_CompanionTheory_GrForm_ev_str
-- name    : GlobalTheory.CompanionTheory.GrForm.ev_str
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:20.528241+00:00
-- url     : https://prove2.me/theorems/3176ff2c-9578-5642-b83e-8edc2d8bf793
-- title:
--   Gr Form: ev str
-- statement:
--   The Gr Form construction uses the ev str property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StCocycle.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StCocycle.lean#L67-L70

import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrForm
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {O : Type} [CommRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O))
variable {q}

theorem GlobalTheory.CompanionTheory.GrForm.ev_str {W : X.Opens} (T : Thick (LL q)) (h : InU W T) (a : O) :
    ev T h (strV q W a) = Ideal.Quotient.mk T.J (T.i a) := by sorry
