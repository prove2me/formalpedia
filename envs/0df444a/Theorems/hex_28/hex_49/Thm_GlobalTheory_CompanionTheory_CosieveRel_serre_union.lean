-- Prove2me | Theorems.hex_28.hex_49.Thm_GlobalTheory_CompanionTheory_CosieveRel_serre_union
-- name    : GlobalTheory.CompanionTheory.CosieveRel.serre_union
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:07:28.542845+00:00
-- url     : https://prove2.me/theorems/28494da2-d64a-56d3-bcb7-6996ae667917
-- title:
--   Cosieve Rel: serre union
-- statement:
--   The Cosieve Rel construction uses the serre union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfUpwardClosedCover.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfUpwardClosedCover.lean#L21-L32

import Mathlib
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_2b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCoverStatement
import Definitions.hex_2a.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequenceStatement
import Definitions.hex_ae.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomologyStatement
import Definitions.hex_22.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphismStatement
import Definitions.hex_e2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIffStatement
import Definitions.hex_47.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechCohomologyFullSubcategoryIsoStatement
import Definitions.hex_cc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfUpwardClosedCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveRel

theorem GlobalTheory.CompanionTheory.CosieveRel.serre_union : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {ι : Type}
    (W : ι → ObjectProperty C) (hW : ∀ α ⦃T T' : C⦄, (T ⟶ T') → W α T → (∃ β, W β T') → W α T') (𝒮 : Serre.{1} R) (n : ℕ),
    (∀ p q, p + q = n → 𝒮.P ((cechH F W q).cx.H p)) → 𝒮.P (HU F (fun T => ∃ α, W α T) n) := by sorry
