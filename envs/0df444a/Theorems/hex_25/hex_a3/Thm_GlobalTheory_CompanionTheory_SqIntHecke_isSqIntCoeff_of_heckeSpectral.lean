-- Prove2me | Theorems.hex_25.hex_a3.Thm_GlobalTheory_CompanionTheory_SqIntHecke_isSqIntCoeff_of_heckeSpectral
-- name    : GlobalTheory.CompanionTheory.SqIntHecke.isSqIntCoeff_of_heckeSpectral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:53:01.942724+00:00
-- url     : https://prove2.me/theorems/25a3d28f-d7a3-5e21-8e09-6c9a71c145f2
-- title:
--   Sq Int Hecke: is Sq Int Coeff of hecke Spectral
-- statement:
--   The Sq Int Hecke construction uses the is Sq Int Coeff of hecke Spectral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableOfHeckeSpectral.lean#L66-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableOfHeckeSpectral.lean#L66-L146

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_90.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSqIntCoeffOfIsSquareIntegrable
import Definitions.hex_fc.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableProdPowMultiIndex
import Definitions.hex_14.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleIrreducibleCentralScalarStatement
import Definitions.hex_49.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientHeckeDecayStatement
import Definitions.hex_f0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanDecompositionCongruenceStatement
import Definitions.hex_0a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetVolumeFormulaStatement
import Definitions.hex_5b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupFiniteVolumeStatement
import Definitions.hex_3a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientCartanTranslateStatement
import Definitions.hex_4f.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupBasisNhdsStatement
import Definitions.hex_d7.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupAntitoneStatement
import Definitions.hex_2f.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqIntHecke

theorem GlobalTheory.CompanionTheory.SqIntHecke.isSqIntCoeff_of_heckeSpectral : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible → IsAdmissible π → Zls.UnitaryCentral π →
    Zls.HeckeSpectral π → IsSqIntCoeff π := by sorry
