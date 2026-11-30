-- Prove2me | solution 1 for GlobalTheory.IwConst.continuous_gau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:17:09.219666+00:00
-- url     : https://prove2.me/submissions/8fcf553b-e499-49db-b1a2-5d418aae33a8

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_d5.hex_07.Thm_GlobalTheory_IwConst_continuous_nrm
import Theorems.hex_fd.hex_5e.Thm_GlobalTheory_IwConst_continuous_len
import Theorems.hex_09.hex_5b.Thm_GlobalTheory_IwConst_continuous_crd
import Theorems.hex_d9.hex_e5.Thm_GlobalTheory_IwConst_continuous_cmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}
namespace GlobalTheory.IwConst
theorem _root_.solution {a b c e : ℕ} (EN : Fin a → Matrix (Fin n) (Fin n) ℂ) (EM : Fin b → Matrix (Fin n) (Fin n) ℂ)
    (EK : Fin c → Matrix (Fin n) (Fin n) ℂ) (EL : Fin e → Matrix (Fin n) (Fin n) ℂ) :
    Continuous (gau EN EM EK EL) := by
  unfold gau
  have h1 : Continuous fun v : (Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ) =>
      cmb EN v.1 + cmb EM v.2.1 + cmb EK v.2.2 :=
    (((continuous_cmb EN).comp continuous_fst).add
      ((continuous_cmb EM).comp (continuous_fst.comp continuous_snd))).add
      ((continuous_cmb EK).comp (continuous_snd.comp continuous_snd))
  exact (continuous_nrm.comp h1).max
    (continuous_len.comp ((continuous_crd EL).comp
      ((continuous_cmb EK).comp (continuous_snd.comp continuous_snd))))
end GlobalTheory.IwConst
