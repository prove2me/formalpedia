-- Prove2me | Theorems.hex_37.hex_b3.Thm_GlobalTheory_CompanionTheory_SaGen_LiftSupp_eB_mul_iB
-- name    : GlobalTheory.CompanionTheory.SaGen.LiftSupp.eB_mul_iB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:56:57.003275+00:00
-- url     : https://prove2.me/theorems/37b33865-54c1-5e34-a2b0-96a19661052d
-- title:
--   Lift Supp: e B mul i B
-- statement:
--   The Lift Supp construction uses the e B mul i B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLiftSpecialSupport.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLiftSpecialSupport.lean#L53-L61

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2e.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLiftSpecialSupport
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.LiftSupp
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]

theorem GlobalTheory.CompanionTheory.SaGen.LiftSupp.eB_mul_iB (P : PlaceMap F K) (y : K ⊗[F] E) :
    algebraMap (AF F) (AF F ⊗[F] E) (P.inj 1) * iB P y = iB P y := by sorry
