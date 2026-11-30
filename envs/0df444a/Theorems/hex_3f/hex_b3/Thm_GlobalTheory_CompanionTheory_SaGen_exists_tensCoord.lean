-- Prove2me | Theorems.hex_3f.hex_b3.Thm_GlobalTheory_CompanionTheory_SaGen_exists_tensCoord
-- name    : GlobalTheory.CompanionTheory.SaGen.exists_tensCoord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:44.763247+00:00
-- url     : https://prove2.me/theorems/3fb37855-f358-5979-96f0-40fcfb7ff408
-- title:
--   Sa Gen: exists tens Coord
-- statement:
--   The Sa Gen construction uses the exists tens Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseVectorPairTwoPlaces.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseVectorPairTwoPlaces.lean#L13-L26

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_c1.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseVectorPairTwoPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SaGen.exists_tensCoord (K : Type) [NontriviallyNormedField K] [Algebra F K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F E) :
    ∃ ψ : (ι → K) → K ⊗[F] E, Continuous ψ ∧ Function.Surjective ψ ∧
      ∀ c : ι → F, ψ (fun i => algebraMap F K (c i)) = inclR K (∑ i, c i • b i) := by sorry
