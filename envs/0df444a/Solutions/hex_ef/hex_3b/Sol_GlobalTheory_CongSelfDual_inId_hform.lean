-- Prove2me | solution 1 for GlobalTheory.CongSelfDual.inId_hform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:01:54.529167+00:00
-- url     : https://prove2.me/submissions/36b35353-5362-446b-97e9-7828149c9739

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_a6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryLatticeCongruenceMemConjugateIdealInf
import Theorems.hex_52.hex_fe.Thm_GlobalTheory_CongSelfDual_hform_mulVec_right
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_63.hex_58.Thm_GlobalTheory_FrameIdeal_col_mem_hatL
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_FrameIdeal_inId_mul
import Theorems.hex_04.hex_73.Thm_GlobalTheory_FrameIdeal_inId_sum
import Theorems.hex_f1.hex_b7.Thm_GlobalTheory_FrameIdeal_mem_hatL_smul_iff
import Theorems.hex_d2.hex_e3.Thm_GlobalTheory_FrameIdeal_selfDual_pair
import Theorems.hex_d1.hex_09.Thm_GlobalTheory_GramFrame_pair_hatL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CongSelfDual
variable {D : D7}
local notation "σA" => Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)
local notation "ιA" => Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)
namespace GlobalTheory.CongSelfDual
theorem _root_.solution {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (hsd : IsSelfDualC V Λ)
    {β : GL (Fin V.rank) (Lev.EAf D)} (hfr : Formalism.L2.DIV.IsFrame β Λ) {𝔪 : Ideal (𝓞 D.host.E)}
    {a b : Fin V.rank → Lev.EAf D} (ha : a ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ)
    (hb : b ∈ Formalism.L2.Herm.hatL (F := D.host.F) (𝔪 • Λ)) :
    GlobalTheory.FrameIdeal.InId (F := D.host.F) 𝔪 (Formalism.UG.hform σA (V.gram.map ιA) a b) := by
  have hc := (GlobalTheory.FrameIdeal.mem_hatL_smul_iff β Λ hfr 𝔪 b).1 hb
  have e : b = β.1 *ᵥ ((β⁻¹).1 *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rw [e, hform_mulVec_right]
  refine GlobalTheory.FrameIdeal.inId_sum _ fun k => GlobalTheory.FrameIdeal.inId_mul ?_ (hc k)
  have hk := GlobalTheory.FrameIdeal.col_mem_hatL hfr k
  rw [Matrix.mulVec_single_one] at hk
  exact GlobalTheory.GramFrame.pair_hatL V.gram Λ (GlobalTheory.FrameIdeal.selfDual_pair hsd) _ _ ha hk
end GlobalTheory.CongSelfDual
