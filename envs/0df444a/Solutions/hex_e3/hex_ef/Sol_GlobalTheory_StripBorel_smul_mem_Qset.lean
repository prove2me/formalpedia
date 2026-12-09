-- Prove2me | solution 1 for GlobalTheory.StripBorel.smul_mem_Qset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:57.776215+00:00
-- url     : https://prove2.me/submissions/26ce3f7a-f817-48af-a57d-b5c75bd9116f

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_bc.hex_2e.Thm_GlobalTheory_UniIndexPrime_mem_uniSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.StripBorel
variable {D : D7}
namespace GlobalTheory.StripBorel
theorem _root_.solution {n ρ : ℕ} {X : Mx D n ρ} {Y : Mx D ρ n} (hYX : Y ⬝ X = 1) (u : GL (Fin ρ) (AE D)) (hu : u ∈ UX D ρ) :
    eInf D • (X ⬝ u.1) ∈ Qset X Y := by
  have hu' := (GlobalTheory.UniIndexPrime.mem_uniSub u).1 hu
  have hm : Y ⬝ (eInf D • (X ⬝ u.1)) = eInf D • u.1 := by rw [Matrix.mul_smul, ← Matrix.mul_assoc, hYX, Matrix.one_mul]
  refine ⟨by rw [hm, Matrix.mul_smul], fun i j hij => ?_, fun i => ?_⟩
  · rw [hm, Matrix.smul_apply, hu'.1 i j hij, smul_zero]
  · rw [hm, Matrix.smul_apply, hu'.2 i, smul_eq_mul, mul_one]
end GlobalTheory.StripBorel
