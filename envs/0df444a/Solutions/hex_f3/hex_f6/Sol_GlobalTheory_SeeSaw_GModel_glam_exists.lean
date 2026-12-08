-- Prove2me | solution 1 for GlobalTheory.SeeSaw.GModel.glam_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:59:44.450252+00:00
-- url     : https://prove2.me/submissions/715dd6b2-55f2-4449-a5e6-15d4e44c36c4

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_77.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDblClosed
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_7f.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsFoldr
import Theorems.hex_9d.hex_4a.Thm_GlobalTheory_SeeSaw_GModel_mat_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.GModel
variable {D : D7} {c : Comm D} {v : VCom c}
namespace GlobalTheory.SeeSaw.GModel
theorem _root_.solution {n : ℕ} {G : Fin n → GLoc v} (P : GPin G) (j : ℕ) (hj : j < D.R.m) (g : GA D (c.V j)) (hg : g ∈ v.JG j) :
    ∃ a, a ≠ 0 ∧ GLam G j g a := by
  have hb : ∀ i, j + ((G i).s + 1 - j) = (G i).s + 1 := fun i => by have := (G i).hs; omega
  refine ⟨_, ?_, fun i => (G i).s + 1 - j, hb, fun i => ⟨_, ((P.lev j hj g).1 hg).2 i _ (hb i) _ ((mat_iff _ _ _ _ _ _).2 rfl)⟩,
    fun i => (mat_iff _ _ _ _ _ _).2 rfl, rfl⟩
  exact Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _
end GlobalTheory.SeeSaw.GModel
