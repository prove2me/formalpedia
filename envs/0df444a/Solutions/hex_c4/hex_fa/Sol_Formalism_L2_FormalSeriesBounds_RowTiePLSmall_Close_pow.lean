-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePLSmall.Close.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:26.48241+00:00
-- url     : https://prove2.me/submissions/6da1b2bb-addd-41f9-a38f-6f3937b265f0

import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Main
import Definitions.hex_c9.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BoundedSums
import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_13.hex_cd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Ord_pow
import Theorems.hex_a2.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_pow
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePLSmall
open PartialDerivEval RowTiePE0 RowTiePProj
variable {C : Type} [Field C] {V : VF C}
variable {σ : Type}
namespace Formalism.L2.FormalSeriesBounds.RowTiePLSmall
namespace Close
theorem _root_.solution {a b : ℕ → MvPowerSeries σ C} (ha : BddS V a) (hb : BddS V b) (h : Close V a b) (k : ℕ) :
    Close V (fun n => a n ^ k) (fun n => b n ^ k) := by
  induction k with
  | zero => simpa using Close.refl (V := V) (fun _ => (1 : MvPowerSeries σ C))
  | succ k ih => simpa only [pow_succ] using Close.mul (ha.pow k) hb ih h
end Close
end Formalism.L2.FormalSeriesBounds.RowTiePLSmall
