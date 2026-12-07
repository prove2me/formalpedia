-- Prove2me | Theorems.hex_37.hex_e1.Thm_GlobalTheory_CompanionTheory_CoreGL_CapScalar_linOf_single
-- name    : GlobalTheory.CompanionTheory.CoreGL.CapScalar.linOf_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:10.410488+00:00
-- url     : https://prove2.me/theorems/37e1127b-3fa1-5ed5-8e05-38f6e834b73c
-- title:
--   Cap Scalar: lin Of single
-- statement:
--   The Cap Scalar construction uses the lin Of single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AutomorphicFunctionRestrictBlock.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AutomorphicFunctionRestrictBlock.lean#L24-L33

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_f8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CapelliLowestGelfandConj
import Definitions.hex_bd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapQdetEtr
import Definitions.hex_d2.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AutomorphicFunctionRestrictBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoreGL GlobalTheory.CompanionTheory.CoreGL.CapScalar

theorem GlobalTheory.CompanionTheory.CoreGL.CapScalar.linOf_single {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A) (a b : Fin n) :
    linOf E (Matrix.single a b 1) = E a b := by sorry
