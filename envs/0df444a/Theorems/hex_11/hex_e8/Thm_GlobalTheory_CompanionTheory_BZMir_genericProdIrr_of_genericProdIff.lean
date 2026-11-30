-- Prove2me | Theorems.hex_11.hex_e8.Thm_GlobalTheory_CompanionTheory_BZMir_genericProdIrr_of_genericProdIff
-- name    : GlobalTheory.CompanionTheory.BZMir.genericProdIrr_of_genericProdIff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:06:57.125342+00:00
-- url     : https://prove2.me/theorems/11e8d3f4-9994-525a-a6f7-80d3cb560fdc
-- title:
--   BZMir: generic Prod Irr of generic Prod Iff
-- statement:
--   The BZMir construction uses the generic Prod Irr of generic Prod Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericProdIrrOfGenericProdIff.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenericProdIrrOfGenericProdIff.lean#L9-L13

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_6a.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericProdIrrOfGenericProdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMir

theorem GlobalTheory.CompanionTheory.BZMir.genericProdIrr_of_genericProdIff :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      GenericProdIff k → GenericProdIrr k := by sorry
