-- Prove2me | solution 1 for GlobalTheory.Published.SiegelSectionIwasawa.isLattice_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:41:16.348173+00:00
-- url     : https://prove2.me/submissions/7eb0a4f0-bcbf-40be-a3f3-34953f581ee7

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
import Theorems.hex_39.hex_49.Thm_GlobalTheory_Published_SiegelSectionIwasawa_mem_lat
import Theorems.hex_be.hex_12.Thm_GlobalTheory_Published_SiegelSectionIwasawa_e_mem
import Theorems.hex_db.hex_c7.Thm_GlobalTheory_Published_SiegelSectionIwasawa_i_mem
import Theorems.hex_11.hex_2c.Thm_P2M_GlobalTheory_Published_SiegelSectionIwasawa_e__mem_b3c2ea7f30dc
import Theorems.hex_17.hex_6b.Thm_GlobalTheory_Published_SiegelSectionIwasawa_decomp
import Theorems.hex_35.hex_cf.Thm_GlobalTheory_Published_SiegelSectionIwasawa_mem_span_of
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_af.hex_15.Thm_GlobalTheory_AdelicMatLat_mem_lat
import Theorems.hex_4d.hex_5f.Thm_GlobalTheory_EtaProduct_decomp
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_HyperbolicCusp_mem_lat
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_26.hex_6f.Thm_GlobalTheory_NormSum_AdLattice_mem_lat
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_UnitarySwap_SelfDual_decomp
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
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
open scoped Matrix NNReal TensorProduct Classical ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelSectionIwasawa
variable {D : D7}
variable {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)
variable {L₀ : Submodule (𝓞 D.host.E) (Fin V₀.rank → D.host.E)}
namespace GlobalTheory.Published.SiegelSectionIwasawa
theorem _root_.solution (h : Submodule.IsLattice D.host.E L₀) : Submodule.IsLattice D.host.E (lat d L₀) := by
  have hs : Submodule.IsLattice D.host.E (stdLattice D.host.E r) := isLattice_stdLattice ..
  constructor
  · have e : lat d L₀ = (stdLattice D.host.E r).map (d.e.mulVecLin.restrictScalars _) ⊔
        L₀.map (d.i₀.mulVecLin.restrictScalars _) ⊔ (stdLattice D.host.E r).map (d.e'.mulVecLin.restrictScalars _) := by
      refine le_antisymm (fun z hz => ?_) (sup_le (sup_le ?_ ?_) ?_)
      · obtain ⟨h1, h2, h3⟩ := (mem_lat d).1 hz
        rw [decomp d z]
        exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩) ⟨_, h3, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩; exact e_mem d hx
      · rintro _ ⟨x, hx, rfl⟩; exact i_mem d hx
      · rintro _ ⟨x, hx, rfl⟩; exact e'_mem d hx
    rw [e]
    exact ((hs.fg.map _).sup (h.fg.map _)).sup (hs.fg.map _)
  · refine eq_top_iff.2 fun z _ => ?_
    rw [decomp d z]
    exact add_mem (add_mem (mem_span_of _ hs (fun _ => e_mem d) _) (mem_span_of _ h (fun _ => i_mem d) _))
      (mem_span_of _ hs (fun _ => e'_mem d) _)
end GlobalTheory.Published.SiegelSectionIwasawa
