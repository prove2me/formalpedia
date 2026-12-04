-- Prove2me | Theorems.hex_31.hex_15.Thm_GlobalTheory_Orb_isProperOrbit_GL
-- name    : GlobalTheory.Orb.isProperOrbit_GL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:13:26.445156+00:00
-- url     : https://prove2.me/theorems/311546a0-6ed4-5d9c-bdf1-f7fc4724ad62
-- title:
--   Orb: is Proper Orbit GL
-- statement:
--   The Orb construction uses the is Proper Orbit GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L280-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L280-L288

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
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
variable {A n : Type} [CommRing A] [IsArtinianRing A] [Fintype n] [DecidableEq n]
variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

theorem GlobalTheory.Orb.isProperOrbit_GL [LocallyCompactSpace A] [SecondCountableTopology A] {g : GL n A} (hg : IsRegSS g.1) :
    IsProperOrbit (cent g) g := by sorry
