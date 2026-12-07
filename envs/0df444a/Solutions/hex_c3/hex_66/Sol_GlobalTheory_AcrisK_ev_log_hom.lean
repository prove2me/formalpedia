-- Prove2me | solution 1 for GlobalTheory.AcrisK.ev_log_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:13.247821+00:00
-- url     : https://prove2.me/submissions/e94f49b4-a4f4-4c4a-9af1-70f57b281391

import Mathlib
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Theorems.hex_da.hex_0c.Thm_GlobalTheory_AcrisK_Ev_unique
import Theorems.hex_d4.hex_63.Thm_GlobalTheory_AcrisK_Ev_C_mul
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_AcrisK_Ev_subst
import Theorems.hex_37.hex_74.Thm_GlobalTheory_AcrisK_ev_ltLog
import Theorems.hex_5a.hex_cf.Thm_GlobalTheory_DiscEval_IsEval_C_mul
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_DiscEval_IsEval_subst
import Theorems.hex_40.hex_5d.Thm_GlobalTheory_DiscEval_Tends_unique
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_LTLog_log_subst_lubinTateHom
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_6f.hex_95.Thm_P2M_Formalism_BasicNotions_Examples__LB_OL_resFinite_1895d1dcc471


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.DiscEval
open GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AcrisK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
variable {K}
variable (K)
variable {K}
variable {π : ↥(OL K)} (hπ : Irreducible π) {f : PowerSeries ↥(OL K)} (hf : IsLubinTateSeries π f)
namespace GlobalTheory.AcrisK
theorem _root_.solution (a : ↥(OL K)) {x y : AK K} (hx : thetaK K x = 0)
    (hy : haveI := OL_resFinite K
      ∀ n, y - ∑ j ∈ Finset.range n, inO K (PowerSeries.coeff j (lubinTateHom hπ hf hf a).toPowerSeries) * x ^ j ∈
        RingHom.ker (thetaK K) ^ n)
    {w : BK K} (hw : Ev (LTLog.log ↥K.1 hπ hf) y w) : w = inK K (oK K a) * ltLog hπ hf x hx := by
  have := OL_resFinite K
  have h := Ev.subst (onDisc_log hπ hf) (isLubinTateLift_lubinTateHom hπ hf hf a).1 hx hy hw
  rw [LTLog.log_subst_lubinTateHom ↥K.1 hπ hf hf a] at h
  exact h.unique (Ev.C_mul _ (ev_ltLog hπ hf x hx))
end GlobalTheory.AcrisK
