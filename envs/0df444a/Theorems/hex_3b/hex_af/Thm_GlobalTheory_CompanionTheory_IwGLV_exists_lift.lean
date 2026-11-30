-- Prove2me | Theorems.hex_3b.hex_af.Thm_GlobalTheory_CompanionTheory_IwGLV_exists_lift
-- name    : GlobalTheory.CompanionTheory.IwGLV.exists_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:14:09.585547+00:00
-- url     : https://prove2.me/theorems/3baf9d93-6221-581a-8d5f-77444c8098bf
-- title:
--   Iw GLV: exists lift
-- statement:
--   The Iw GLV construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlValuedDatum.lean#L238-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriGlValuedDatum.lean#L238-L256

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwGLV.exists_lift {g : GL (Fin n) L} (h1 : IsInt (g : Matrix (Fin n) (Fin n) L))
    (h2 : IsInt ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)) :
    ∃ g' : GL (Fin n) (OL L), iO L n g' = g := by sorry
