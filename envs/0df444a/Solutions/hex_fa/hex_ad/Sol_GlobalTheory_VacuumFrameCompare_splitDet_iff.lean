-- Prove2me | solution 1 for GlobalTheory.VacuumFrameCompare.splitDet_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:15:09.282241+00:00
-- url     : https://prove2.me/submissions/1562a81e-757c-4ba2-8720-775a24c66cc1

import Mathlib
import Definitions.hex_5a.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VacuumCharacterDeterminant
import Definitions.hex_cb.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GammaMembershipConditions
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_f6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOfOrth
import Theorems.hex_79.hex_bf.Thm_GlobalTheory_VacuumFrameCompare_eq_or_eq_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_fb.hex_f7.Thm_GlobalTheory_PlaceModelSum_isSplitIdem_cA
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open GlobalTheory.Ker GlobalTheory.IndefiniteRowSideFullHecke Filter Topology
open scoped TensorProduct ComplexConjugate ComplexOrder Classical ENNReal
open GlobalTheory GlobalTheory.VacuumFrameCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.VacuumFrameCompare
theorem _root_.solution {T : HSp D} (k : GA D T) (x : (AE D)ˣ) : RealPointEmbeddings.IsSplitDet k x ↔ VacuumCharacterDeterminant.IsSplitDet T k x := by
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ v ε hε => ?_, fun h => ⟨fun e he => ?_, fun ε hε => ?_⟩⟩
  · by_cases hs : ∃ e, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) ε
    · obtain ⟨e, he, h3⟩ := hs
      rcases h1 e he with h4 | h4
      · exact Or.inl ⟨e, he, h3, h4⟩
      · refine Or.inl ⟨cA D e, GlobalTheory.PlaceModelSum.isSplitIdem_cA he, ?_, ?_⟩
        · rw [GlobalTheory.LatVac.cA_cA, add_comm, h3]
        · rw [GlobalTheory.LatVac.cA_cA]; exact h4
    · exact Or.inr ⟨hs, h2 ε ⟨⟨v, hε⟩, hs⟩⟩
  · obtain ⟨v, ε, hε, h3⟩ := he.2.2
    rcases h v ε hε with ⟨e', he', h4, h5⟩ | ⟨h4, -⟩
    · rcases eq_or_eq_conj he he' (h3.trans h4.symm) with rfl | rfl
      · exact Or.inl h5
      · rw [GlobalTheory.LatVac.cA_cA]; exact Or.inr h5
    · exact absurd ⟨e, he, h3⟩ h4
  · obtain ⟨⟨v, hv⟩, hn⟩ := hε
    rcases h v ε hv with ⟨e', he', h4, -⟩ | ⟨-, h4⟩
    · exact absurd ⟨e', he', h4⟩ hn
    · exact h4
end GlobalTheory.VacuumFrameCompare
