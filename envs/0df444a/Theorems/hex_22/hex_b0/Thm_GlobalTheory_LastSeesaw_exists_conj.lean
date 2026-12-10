-- Prove2me | Theorems.hex_22.hex_b0.Thm_GlobalTheory_LastSeesaw_exists_conj
-- name    : GlobalTheory.LastSeesaw.exists_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:09:15.758111+00:00
-- url     : https://prove2.me/theorems/22b061d0-7ec9-577c-a09c-c3fbbe683175
-- title:
--   Last Seesaw: exists conj
-- statement:
--   The Last Seesaw construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastSeesawPeriodNonvanishing.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastSeesawPeriodNonvanishing.lean#L174-L179

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_4d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTensorRuleTargetOrthogonalSum
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumCommutantPreservesLatticeVacua
import Definitions.hex_de.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightOrthogonalSumComparableStatement
import Definitions.hex_ea.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalVacuumIrreducibilityStatement
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilKernelFunctionalSuperpositionIsTameStatement
import Definitions.hex_16.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastSeesawPeriodNonvanishing
import Theorems.hex_b8.hex_4a.Thm_GlobalTheory_EtaProduct_exists_conj
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_LFun_IsInertChart_exists_conj
import Theorems.hex_97.hex_82.Thm_GlobalTheory_LFun_IsSplitChart_exists_conj
import Theorems.hex_a1.hex_07.Thm_GlobalTheory_LevSplit_exists_conj
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LocalConjugacy_exists_conj
import Theorems.hex_b6.hex_a2.Thm_GlobalTheory_Mem_Vol_Scale_Sorts_exists_conj
import Theorems.hex_c2.hex_85.Thm_GlobalTheory_UnRep_NormOne_exists_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.LastSeesaw
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.LastSeesaw.exists_conj {S L : HSp D} {χS χz : (AE D)ˣ →* Circle} {omz : Om S (negSp L)}
    (hz : IsWeilDatumO ψ S (negSp L) χS⁻¹ χz omz) : ∃ omL : Om S L, IsWeilDatumO ψ S L χS χz⁻¹ omL ∧
      ∀ g (f : WO S (negSp L) → ℂ), IsThetaFunO ψ S (negSp L) f →
        omL (g, 1) (star f : WO S L → ℂ) 0 = star (omz (g, 1) f 0) := by sorry
