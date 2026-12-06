-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.exists_good_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:11.585585+00:00
-- url     : https://prove2.me/submissions/80870002-58ea-4558-b712-d0d7a3e0774d

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_f9.hex_c5.Thm_GlobalTheory_RegSch_Inhab_mem_sumLattice
import Theorems.hex_c1.hex_dc.Thm_GlobalTheory_RegSch_Inhab_isLattice_sumLattice
import Theorems.hex_52.hex_54.Thm_GlobalTheory_RegSch_Inhab_isSelfDualAt_sumLattice
import Theorems.hex_8f.hex_b9.Thm_GlobalTheory_RegSch_Inhab_exists_frame
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
namespace GlobalTheory.RegSch.Inhab
theorem _root_.solution {T T' : HSp D} {t : ℕ} (d : HypDec T T' t) (l' : Lvl T') (h : l'.Good) :
    ∃ l : Lvl T, l.Good ∧ Compat d l l' :=
  let ⟨c, hc, hf⟩ := exists_frame d l' h.2.2
  ⟨⟨sumLattice d l'.L, c⟩, ⟨isLattice_sumLattice d h.1, isSelfDualAt_sumLattice d h.1 h.2.1, hc⟩, mem_sumLattice d, hf⟩
end GlobalTheory.RegSch.Inhab
