-- Prove2me | Theorems.hex_0f.hex_42.Thm_GlobalTheory_TensLen_sum_norm_dual
-- name    : GlobalTheory.TensLen.sum_norm_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:55:23.51175+00:00
-- url     : https://prove2.me/theorems/0f421a70-1231-5bb3-b327-f6319bda27d9
-- title:
--   Tens Len: sum norm dual
-- statement:
--   The Tens Len construction uses the sum norm dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LenEqOfUnitriangular.lean#L119-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LenEqOfUnitriangular.lean#L119-L135

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ac.hex_36.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IntegrableOnIoiTruncatedPowerMoment
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TensLen
open Formalism.HermitianLatticeCounting.ExpansionTerms (majorantDistance)

theorem GlobalTheory.TensLen.sum_norm_dual {n : ℕ} (H g : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ = H) (hHH : H * H = 1)
    (hg : gᴴ * H * g = H) (hu : IsUnit g.det) (f : Fin n → ℂ) :
    ∑ c, ‖(dualM g⁻¹ *ᵥ (fun c => Formalism.QuantumDeterminants.herm H (Pi.single c 1) f)) c‖ ^ 2 = ∑ c, ‖(g⁻¹ *ᵥ f) c‖ ^ 2 := by sorry
