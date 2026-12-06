-- Prove2me | Theorems.hex_05.hex_eb.Thm_GlobalTheory_AcrisDisc_le_norm_mul_coprime
-- name    : GlobalTheory.AcrisDisc.le_norm_mul_coprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:45:58.187404+00:00
-- url     : https://prove2.me/theorems/05eb473d-c373-58c2-b043-7fdd749d5540
-- title:
--   Acris Disc: le norm mul coprime
-- statement:
--   The Acris Disc construction uses the le norm mul coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAcrisRingHomBounded.lean#L155-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAcrisRingHomBounded.lean#L155-L174

import Mathlib
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSeedDiscNormBoundsStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_e5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.AcrisDisc
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
variable {bk}

theorem GlobalTheory.AcrisDisc.le_norm_mul_coprime (hL : ∀ y : bk.DA bk.ρ₀, ‖(l : bk.DA bk.ρ₀) * y‖ = (l : ℝ)⁻¹ * ‖y‖)
    {m : ℕ} (hm : ¬ l ∣ m) (w : bk.DA bk.ρ₀) : ‖w‖ ≤ ‖(m : bk.DA bk.ρ₀) * w‖ := by sorry
