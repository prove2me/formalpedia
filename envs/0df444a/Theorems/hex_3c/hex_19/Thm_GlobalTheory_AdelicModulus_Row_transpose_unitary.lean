-- Prove2me | Theorems.hex_3c.hex_19.Thm_GlobalTheory_AdelicModulus_Row_transpose_unitary
-- name    : GlobalTheory.AdelicModulus.Row.transpose_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:10.092769+00:00
-- url     : https://prove2.me/theorems/3c1971bb-0acd-53e9-b3f9-3af0708e3aaf
-- title:
--   Row: transpose unitary
-- statement:
--   The Row construction uses the transpose unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHermNDInvTranspose.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHermNDInvTranspose.lean#L10-L23

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_d8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHermNDInvTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdelicModulus GlobalTheory.AdelicModulus.Row

theorem GlobalTheory.AdelicModulus.Row.transpose_unitary {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
    (s : A →+* A) {J K g : Matrix n n A} (hKJ : K * J = 1)
    (hg : Formalism.UG.cT s g * J * g = J) : Formalism.UG.cT s gᵀ * Kᵀ * gᵀ = Kᵀ := by sorry
