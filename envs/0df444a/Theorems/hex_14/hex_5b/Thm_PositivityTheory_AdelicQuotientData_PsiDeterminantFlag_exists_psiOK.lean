-- Prove2me | Theorems.hex_14.hex_5b.Thm_PositivityTheory_AdelicQuotientData_PsiDeterminantFlag_exists_psiOK
-- name    : PositivityTheory.AdelicQuotientData.PsiDeterminantFlag.exists_psiOK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:21.486757+00:00
-- url     : https://prove2.me/theorems/145b14f4-d0de-5533-8385-88fbf60917f4
-- title:
--   Psi Determinant Flag: exists psi OK
-- statement:
--   The Psi Determinant Flag construction uses the exists psi OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PsiDeterminantFlag.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/PsiDeterminantFlag.lean#L17-L20

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_07.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUnipBOfMemUnipotent
import Definitions.hex_48.hex_d9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PsiDeterminantFlag
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PsiDeterminantFlag

theorem PositivityTheory.AdelicQuotientData.PsiDeterminantFlag.exists_psiOK {E : Type} [Field E] [NumberField E] (w : Pl E) :
    ∃ χ : AddChar (w.adicCompletion E) ℂ, PositivityTheory.JacquetShalikaLocal.PsiOK χ := by sorry
