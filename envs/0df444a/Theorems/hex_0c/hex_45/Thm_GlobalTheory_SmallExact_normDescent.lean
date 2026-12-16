-- Prove2me | Theorems.hex_0c.hex_45.Thm_GlobalTheory_SmallExact_normDescent
-- name    : GlobalTheory.SmallExact.normDescent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:58:56.460679+00:00
-- url     : https://prove2.me/theorems/0c4557db-f6d3-5736-9118-581ccd6ffd2a
-- title:
--   Small Exact: norm Descent
-- statement:
--   The Small Exact construction uses the norm Descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SmallFrameAtColumn.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SmallFrameAtColumn.lean#L19-L44

import Mathlib
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardEqIffStabilizer
import Definitions.hex_fd.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompleteSplittingCompositumDegreeOnePrime
import Definitions.hex_f0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContainsRayFieldComp
import Definitions.hex_d9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmallFrameAtColumn
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_91.hex_a3.Thm_GlobalTheory_TwistIndex_Reads_comap
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2
  GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SmallExact

theorem GlobalTheory.SmallExact.normDescent : ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (n : ℕ)
    (𝔓 : HeightOneSpectrum (𝓞 E)) (π : 𝓞 E), (Ideal.absNorm 𝔓.asIdeal).Prime → 𝔓.asIdeal = Ideal.span {π} →
    π - 1 ∈ Ideal.span {(n : 𝓞 E)} → ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔓.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E)) = 𝔭.asIdeal ∧ Ideal.absNorm 𝔓.asIdeal = Ideal.absNorm 𝔭.asIdeal ∧
      ∃ α : 𝓞 K, 𝔭.asIdeal = Ideal.span {α} ∧ α - 1 ∈ Ideal.span {(n : 𝓞 K)} := by sorry
