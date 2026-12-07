-- Prove2me | Theorems.hex_35.hex_6d.Thm_GlobalTheory_FrobRoots_thetaK_eq
-- name    : GlobalTheory.FrobRoots.thetaK_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:44.0352+00:00
-- url     : https://prove2.me/theorems/356dd81a-c08b-5de0-9af2-ab8bc5508a56
-- title:
--   Frob Roots: theta K eq
-- statement:
--   The Frob Roots construction uses the theta K eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfTiltCompatibleSequence.lean#L99-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfTiltCompatibleSequence.lean#L99-L120

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfTiltCompatibleSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.FrobRoots
open Ideal

theorem GlobalTheory.FrobRoots.thetaK_eq : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)), Irreducible π → ∀ (v : ℕ → OC l) (ω : ℕ → AK K),
    (∀ n, intToOC K π * v (n + 1) + v (n + 1) ^ l ^ fK K = v n) →
    GlobalTheory.LTTilt.IsTiltOf (fK K) (intToOC K π) (red K (ω 0)) v → (∀ n, frobq K (ω (n + 1)) = ω n) →
    frobq K (ω 0) = inO K π * ω 0 + ω 0 ^ l ^ fK K → ∀ n, thetaK K (ω n) = v n := by sorry
