-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.isLattice_sumLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:32.954055+00:00
-- url     : https://prove2.me/submissions/a4678e72-eefb-406e-bfbd-16813365acb0

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_54.hex_ac.Thm_GlobalTheory_RegSch_Inhab_e_mem
import Theorems.hex_53.hex_64.Thm_P2M_GlobalTheory_RegSch_Inhab_e__mem_9f648e93437e
import Theorems.hex_44.hex_6b.Thm_P2M_GlobalTheory_RegSch_Inhab_i__mem_c2b7307b2af2
import Theorems.hex_d8.hex_18.Thm_GlobalTheory_RegSch_Inhab_decomp
import Theorems.hex_e7.hex_8e.Thm_GlobalTheory_RegSch_Inhab_mulVec_mem_span
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}
namespace GlobalTheory.RegSch.Inhab
theorem _root_.solution (hL : Submodule.IsLattice D.host.E L') : Submodule.IsLattice D.host.E (sumLattice d L') := by
  have hs : Submodule.IsLattice D.host.E (stdLattice D.host.E t) := isLattice_stdLattice
  refine ⟨?_, eq_top_iff.2 fun z _ => ?_⟩
  · have e : sumLattice d L' = (stdLattice D.host.E t).map (d.e.mulVecLin.restrictScalars _) ⊔
        L'.map (d.i₀.mulVecLin.restrictScalars _) ⊔ (stdLattice D.host.E t).map (d.e'.mulVecLin.restrictScalars _) := by
      refine le_antisymm (fun z hz => ?_) (sup_le (sup_le ?_ ?_) ?_)
      · rw [decomp d z]
        exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨_, hz.1, rfl⟩ ⟨_, hz.2.1, rfl⟩) ⟨_, hz.2.2, rfl⟩
      · rintro _ ⟨a, ha, rfl⟩; exact e_mem d ha
      · rintro _ ⟨a, ha, rfl⟩; exact i₀_mem d ha
      · rintro _ ⟨a, ha, rfl⟩; exact e'_mem d ha
    rw [e]
    exact ((hs.fg.map _).sup (hL.fg.map _)).sup (hs.fg.map _)
  · rw [decomp d z]
    exact add_mem (add_mem (mulVec_mem_span _ hs (fun _ => e_mem d) _) (mulVec_mem_span _ hL (fun _ => i₀_mem d) _))
      (mulVec_mem_span _ hs (fun _ => e'_mem d) _)
end GlobalTheory.RegSch.Inhab
