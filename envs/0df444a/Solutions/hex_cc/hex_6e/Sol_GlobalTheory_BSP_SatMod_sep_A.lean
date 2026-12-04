-- Prove2me | solution 1 for GlobalTheory.BSP.SatMod.sep_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:58:43.508473+00:00
-- url     : https://prove2.me/submissions/da7d6980-76d0-4893-8d95-f7e5b67a6ba5

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_13.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEvWIsUnitInjectiveDvd
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFacts
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentField
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_6e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmodEqIffDvd
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedMembershipLimit
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.SatMod
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
namespace GlobalTheory.BSP.SatMod
theorem _root_.solution (x : Ainf l) (hx : ∀ k : ℕ, (l : Ainf l) ^ k ∣ x) : x = 0 := by
  haveI : IsAdicComplete (Ideal.span {(l : Ainf l)}) (Ainf l) := WittVector.isAdicCompleteIdealSpanP
  refine IsHausdorff.haus' (I := Ideal.span {(l : Ainf l)}) x fun k => ?_
  rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.mem_span_singleton]
  exact hx k
end GlobalTheory.BSP.SatMod
