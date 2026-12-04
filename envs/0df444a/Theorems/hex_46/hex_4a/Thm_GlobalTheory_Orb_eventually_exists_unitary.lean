-- Prove2me | Theorems.hex_46.hex_4a.Thm_GlobalTheory_Orb_eventually_exists_unitary
-- name    : GlobalTheory.Orb.eventually_exists_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:34.918873+00:00
-- url     : https://prove2.me/theorems/464ab0be-386a-5708-9973-07db54344841
-- title:
--   Orb: eventually exists unitary
-- statement:
--   The Orb construction uses the eventually exists unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L186-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L186-L224

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {k : Type} [NontriviallyNormedField k] [CompleteSpace k]
variable (k) {R : Type} [Ring R] [Algebra k R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousSMul k R] [T2Space R]
  [FiniteDimensional k R]
variable {k}

theorem GlobalTheory.Orb.eventually_exists_unitary (h2 : (2 : k) ≠ 0) (s : R →ₗ[k] R) (hm : ∀ a b, s (a * b) = s b * s a)
    (hs : ∀ a, s (s a) = a) {g : R} (hg : g * s g = 1) :
    ∀ᶠ y in 𝓝 (1 : R), ∀ h, s h * h = 1 → h * y = y * g → ∃ u : Rˣ, s u * u = 1 ∧ h * u = u * g := by sorry
