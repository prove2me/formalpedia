-- Prove2me | Theorems.hex_2f.hex_c5.Thm_GlobalTheory_Mem_Col2_IdxEx_isAdmissibleIntegralBasisChange_one
-- name    : GlobalTheory.Mem.Col2.IdxEx.isAdmissibleIntegralBasisChange_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:15:02.309064+00:00
-- url     : https://prove2.me/theorems/2fc5a25d-87c0-5def-b91e-331b59ad2d22
-- title:
--   Idx Ex: is Admissible Integral Basis Change one
-- statement:
--   The Idx Ex construction uses the is Admissible Integral Basis Change one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAdmissibleIntegralBasisChangeOne.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAdmissibleIntegralBasisChangeOne.lean#L24-L25

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_71.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
import Definitions.hex_e7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingIntegrandBoundedSchwartz
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem GlobalTheory.Mem.Col2.IdxEx.isAdmissibleIntegralBasisChange_one (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) : admitted Pr j P (1 : AutY X R j) := by sorry
