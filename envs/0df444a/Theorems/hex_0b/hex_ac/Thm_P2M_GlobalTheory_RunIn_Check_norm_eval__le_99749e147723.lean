-- Prove2me | Theorems.hex_0b.hex_ac.Thm_P2M_GlobalTheory_RunIn_Check_norm_eval__le_99749e147723
-- name    : P2M_GlobalTheory_RunIn_Check_norm_eval__le_99749e147723
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:20:08.010485+00:00
-- url     : https://prove2.me/theorems/0bacd551-53ee-5d11-9d85-f307cab732fc
-- title:
--   P2 M Global Theory Run In Check norm eval  le 99749e147723: P2 M Global Theory Run In Check norm eval  le 99749e147723
-- statement:
--   The P2 M Global Theory Run In Check norm eval  le 99749e147723 construction uses the P2 M Global Theory Run In Check norm eval  le 99749e147723 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsLawsCoreGamAt.lean#L52-L59

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {K : Type} [Field K] {ι : Type} (σ : K →+* ℂ)

theorem P2M_GlobalTheory_RunIn_Check_norm_eval__le_99749e147723 (P : MvPolynomial ι K) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖MvPolynomial.eval₂ σ z P‖ ≤ l1At σ P := by sorry

alias «GlobalTheory».«RunIn».«Check».«norm_eval₂_le» := P2M_GlobalTheory_RunIn_Check_norm_eval__le_99749e147723
