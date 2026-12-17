-- Prove2me | Theorems.hex_04.hex_32.Thm_UpperTheory_GalN_V_winC_of_unitary
-- name    : UpperTheory.GalN.V.winC_of_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:33:26.570397+00:00
-- url     : https://prove2.me/theorems/04324944-6fb7-58ba-bc52-38702c5d73f4
-- title:
--   V: win C of unitary
-- statement:
--   The V construction uses the win C of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/WinSat.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/WinSat.lean#L15-L32

import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
import Definitions.hex_26.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsoOfFrob
import Definitions.hex_c4.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_JacquetShalikaBound
import Definitions.hex_d6.hex_09.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SameSatTwist
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_07.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLetterRealExponentEqZeroIffIsUnitary
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentUnitarisableTwist
import Definitions.hex_f1.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_WinSat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model UpperTheory.V.Af
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}

theorem UpperTheory.GalN.V.winC_of_unitary {π : CG K n} (hu : π.IsUnitary) {w : HeightOneSpectrum (𝓞 K)} {B : Multiset ℂˣ} (hB : π.HasSat w B) :
    WinC 1 (Real.sqrt (normV w)) (B.map fun b : ℂˣ => (b : ℂ)) := by sorry
