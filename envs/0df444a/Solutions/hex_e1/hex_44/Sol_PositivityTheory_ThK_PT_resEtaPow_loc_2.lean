-- Prove2me | solution 2 for PositivityTheory.ThK.PT.resEtaPow_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:48:10.882667+00:00
-- url     : https://prove2.me/submissions/885bbf4b-ceff-4eb1-8ebf-6cb445fd6d0b

import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Theorems.hex_6e.hex_ad.Thm_PositivityTheory_ThK_PT_loc_algebraMap
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_c1.hex_cf.Thm_GlobalTheory_IdeleNormChar_normSign_eq_one_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_38.Thm_GlobalTheory_LFun_normSign_localIdele
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_f2.hex_0f.Thm_GlobalTheory_QuadSymbol_eta_eq_one_iff
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Neutral.B1 (localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.ThK.PT
theorem _root_.solution (h2 : Module.finrank F E = 2) {χ : Chr F E} {m : ℕ}
    (hχ : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ m) {χv : (Ev E v)ˣ →* Circle} (H : IsLocChar χ v χv) :
    ResEtaPow (R := Fv F v) ⊥ χv m := fun a => by
  classical
  have : Algebra.IsQuadraticExtension F E := { finrank_eq_two' := h2 }
  have key : ∀ a : (AF F)ˣ, GlobalTheory.IdeleNormChar.normSign E a = 1 ↔
      a ∈ (Units.map (algebraMap F (AF F)).toMonoidHom).range ⊔
        (Units.map (Algebra.norm (AF F) : AF F ⊗[F] E →* AF F)).range := fun a => by
    rw [GlobalTheory.IdeleNormChar.normSign_eq_one_iff, Subgroup.mem_sup]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨_, ⟨t, rfl⟩, _, ht, mul_div_cancel _ _⟩
    · rintro ⟨_, ⟨t, rfl⟩, z, hz, rfl⟩
      exact ⟨t, (mul_div_cancel_left _ z).symm ▸ hz⟩
  rw [loc_algebraMap H, hχ]
  refine if_congr ?_ rfl rfl
  rw [← key, normSign_localIdele, GlobalTheory.QuadSymbol.eta_eq_one_iff, bot_sup_eq]
  rfl
end PositivityTheory.ThK.PT
