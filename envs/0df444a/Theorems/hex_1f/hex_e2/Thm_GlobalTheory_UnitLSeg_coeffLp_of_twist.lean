-- Prove2me | Theorems.hex_1f.hex_e2.Thm_GlobalTheory_UnitLSeg_coeffLp_of_twist
-- name    : GlobalTheory.UnitLSeg.coeffLp_of_twist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:05:12.54347+00:00
-- url     : https://prove2.me/theorems/1fe2d45d-5e0d-5176-842b-6cd5708b5b69
-- title:
--   Unit LSeg: coeff Lp of twist
-- statement:
--   The Unit LSeg construction uses the coeff Lp of twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarySegmentOfCentralUnit.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarySegmentOfCentralUnit.lean#L44-L52

import Mathlib
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrableStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_eb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySegmentOfCentralUnit
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.UnitLSeg
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.UnitLSeg.coeffLp_of_twist {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℝ}
    {π : Representation ℂ (GL (Fin N) k) V} {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) (hu : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (h : CoeffLp p (twist π (detChar (Fin N) χ))) : CoeffLp p π := by sorry
