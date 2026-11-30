-- Prove2me | Theorems.hex_1e.hex_84.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_sub_smul_right
-- name    : GlobalTheory.CompanionTheory.SaGen.ReflList.hform_sub_smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:16:59.646129+00:00
-- url     : https://prove2.me/theorems/1e84edcf-ae1f-56e8-860c-93f4f268aa99
-- title:
--   Refl List: hform sub smul right
-- statement:
--   The Refl List construction uses the hform sub smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L35-L38

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)

theorem GlobalTheory.CompanionTheory.SaGen.ReflList.hform_sub_smul_right (s : R) (x y z : Fin M → R) :
    hform c Jm z (x - s • y) = hform c Jm z x - s * hform c Jm z y := by sorry
