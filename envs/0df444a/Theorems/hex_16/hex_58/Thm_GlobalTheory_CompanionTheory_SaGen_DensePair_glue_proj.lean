-- Prove2me | Theorems.hex_16.hex_58.Thm_GlobalTheory_CompanionTheory_SaGen_DensePair_glue_proj
-- name    : GlobalTheory.CompanionTheory.SaGen.DensePair.glue_proj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:13:00.82913+00:00
-- url     : https://prove2.me/theorems/1658cd6b-2f83-5357-a27b-3444f29449b2
-- title:
--   Dense Pair: glue proj
-- statement:
--   The Dense Pair construction uses the glue proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseDiagonalTwoPlaces.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseDiagonalTwoPlaces.lean#L61-L63

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_f8.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.DensePair
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SaGen.DensePair.glue_proj (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (a : AF F) :
    glue S₁ S₂ (fun v => (placeMapFin v.1).proj a, fun w => (placeMapInf w.1).proj a) = sumIdem S₁ S₂ * a := by sorry
