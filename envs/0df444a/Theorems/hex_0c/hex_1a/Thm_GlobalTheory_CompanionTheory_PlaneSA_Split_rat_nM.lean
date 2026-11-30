-- Prove2me | Theorems.hex_0c.hex_1a.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_rat_nM
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Split.rat_nM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:06:59.476256+00:00
-- url     : https://prove2.me/theorems/0c1a2722-f8fb-5ba3-9085-4c37d4ed7f4e
-- title:
--   Split: rat n M
-- statement:
--   The Split construction uses the rat n M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean#L223-L227

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Split
variable {F : Type} [Field F] {d β : F} {R R' : Type} [CommRing R] [Algebra F R] [CommRing R']
  [Algebra F R']

theorem GlobalTheory.CompanionTheory.PlaneSA.Split.rat_nM {K : Type} [Field K] [Algebra F K] (a b : F) :
    (rat (nM (algebraMap F F d) (algebraMap F F a) (algebraMap F F b) (algebraMap F F β)) : Q d β K) =
      nM (algebraMap F K d) (algebraMap F K a) (algebraMap F K b) (algebraMap F K β) := by sorry
