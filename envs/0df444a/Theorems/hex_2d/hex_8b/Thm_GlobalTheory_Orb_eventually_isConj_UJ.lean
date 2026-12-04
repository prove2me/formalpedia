-- Prove2me | Theorems.hex_2d.hex_8b.Thm_GlobalTheory_Orb_eventually_isConj_UJ
-- name    : GlobalTheory.Orb.eventually_isConj_UJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:12.908596+00:00
-- url     : https://prove2.me/theorems/2d8bc84c-1c1c-52f0-b8f7-b67bc8829fc7
-- title:
--   Orb: eventually is Conj UJ
-- statement:
--   The Orb construction uses the eventually is Conj UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L298-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L298-L327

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
variable (k : Type) [NontriviallyNormedField k] [CompleteSpace k] {A n : Type} [CommRing A] [Algebra k A]
  [FiniteDimensional k A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul k A] [T2Space A]
  [Fintype n] [DecidableEq n] {σ : A →+* A} {J : Matrix n n A}

theorem GlobalTheory.Orb.eventually_isConj_UJ (h2 : (2 : k) ≠ 0) (hk : ∀ (c : k) a, σ (c • a) = c • σ a) (hσ : ∀ a, σ (σ a) = a)
    (hJ : IsHerm σ J) (hd : IsUnit J.det) {g : Formalism.UG.UJ σ J} (hg : IsRegSS g.1.1) :
    ∀ᶠ h : Formalism.UG.UJ σ J in 𝓝 g, h.1.1.charpoly = g.1.1.charpoly → IsConj g h := by sorry
