-- Prove2me | Theorems.hex_04.hex_f8.Thm_GlobalTheory_CuspCoef_torusElt_eq_mul
-- name    : GlobalTheory.CuspCoef.torusElt_eq_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:37:50.232634+00:00
-- url     : https://prove2.me/theorems/04f8d1a2-01f8-5424-a45e-fbb5381ccb81
-- title:
--   Cusp Coef: torus Elt eq mul
-- statement:
--   The Cusp Coef construction uses the torus Elt eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L182-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSupercuspidalOfIsCuspidal.lean#L182-L192

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CuspCoef.torusElt_eq_mul {N : ℕ} (ϖ : kˣ) (ν : Fin N → ℤ) (c : ℤ) :
    GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν = GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ (fun _ => c) *
      GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ (fun i => ν i - c) := by sorry
