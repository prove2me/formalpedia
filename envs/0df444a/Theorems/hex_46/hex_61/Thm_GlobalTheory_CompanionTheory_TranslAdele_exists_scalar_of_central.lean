-- Prove2me | Theorems.hex_46.hex_61.Thm_GlobalTheory_CompanionTheory_TranslAdele_exists_scalar_of_central
-- name    : GlobalTheory.CompanionTheory.TranslAdele.exists_scalar_of_central
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:38:13.645669+00:00
-- url     : https://prove2.me/theorems/4661f7c0-060c-5245-be46-4171d663b0e1
-- title:
--   Transl Adele: exists scalar of central
-- statement:
--   The Transl Adele construction uses the exists scalar of central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsScalarOfCentral.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsScalarOfCentral.lean#L19-L28

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsScalarOfCentral
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TranslAdele

theorem GlobalTheory.CompanionTheory.TranslAdele.exists_scalar_of_central {K : Type} [Field K] {n : ℕ} (z : GL (Fin n) K)
    (hz : ∀ h : GL (Fin n) K, z * h = h * z) : ∃ c : K, z.val = Matrix.scalar (Fin n) c := by sorry
