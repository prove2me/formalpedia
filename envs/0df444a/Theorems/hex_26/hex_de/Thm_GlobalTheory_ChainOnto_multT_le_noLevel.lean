-- Prove2me | Theorems.hex_26.hex_de.Thm_GlobalTheory_ChainOnto_multT_le_noLevel
-- name    : GlobalTheory.ChainOnto.multT_le_noLevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:09:45.798242+00:00
-- url     : https://prove2.me/theorems/26dec533-8784-58c4-83ec-f52974011d0c
-- title:
--   Chain Onto: mult T le no Level
-- statement:
--   The Chain Onto construction uses the mult T le no Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftUpwardsInCuspSpan.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftUpwardsInCuspSpan.lean#L22-L28

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_ce.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemMultiplicitySpaceLevelOfKFiniteTensorsStatement
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepRealThetaRuleOfNodesFarApartStatement
import Definitions.hex_23.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainStepWeilDatumNonzeroFockVacuumStatement
import Definitions.hex_7d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftUpwardMultiplicityCuspidalRealTypeStatement
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftUpwardsInCuspSpan
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ChainOnto
variable {D : D7}

theorem GlobalTheory.ChainOnto.multT_le_noLevel {V : HSp D} {S : D.what₂.Tau → SPar} (θ : InfFam D) (M : DSModel V S) (J : Set (GA D V))
    (χ : GA D V → ℂ) : MultT θ M J χ ≤ MultT θ M ∅ 1 := by sorry
