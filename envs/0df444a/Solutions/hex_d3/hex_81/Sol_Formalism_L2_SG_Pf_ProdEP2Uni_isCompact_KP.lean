-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Uni.isCompact_KP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:49:07.889881+00:00
-- url     : https://prove2.me/submissions/f556dcce-4aa4-4be0-ad15-3444f90bbc42

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
import Theorems.hex_35.hex_d8.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_mem_KP
import Theorems.hex_73.hex_a5.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_isClosed_intLowSet
import Theorems.hex_a2.hex_f6.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_isClosed_intUpSet
import Theorems.hex_56.hex_5c.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_isCompact_intLowSet
import Theorems.hex_89.hex_14.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_isCompact_intUpSet
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_81.hex_59.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_t2E
import Theorems.hex_5d.hex_0b.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_topE
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_e8.hex_48.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_continuous_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Uni
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}
namespace Formalism.L2.SG.Pf.ProdEP2Uni
theorem _root_.solution (hRc : IsCompact ((M p).R : Set (D.s.atP p).Ep)) : IsCompact (KP M p : Set (GG p)) := by
  haveI := (D.s.atP p).lf
  haveI := topE (M p)
  haveI := t2E (M p)
  let ι : GG p → (MP p × (MP p)ᵐᵒᵖ) × (MP p × (MP p)ᵐᵒᵖ) :=
    fun x => (Units.embedProduct _ x.1, Units.embedProduct _ x.2.unop)
  have hι : Topology.IsClosedEmbedding ι :=
    Units.isClosedEmbedding_embedProduct.prodMap
      (Units.isClosedEmbedding_embedProduct.comp MulOpposite.opHomeomorph.symm.isClosedEmbedding)
  have hIL := isCompact_intLowSet M hRc
  have hIU := isCompact_intUpSet M hRc
  let Kset : Set ((MP p × (MP p)ᵐᵒᵖ) × (MP p × (MP p)ᵐᵒᵖ)) :=
    ({l : MP p | TieN.IntLow (M p) l} ×ˢ (MulOpposite.op '' {l : MP p | TieN.IntLow (M p) l})) ×ˢ
      ({l : MP p | TieN.IntUp (M p) l} ×ˢ (MulOpposite.op '' {l : MP p | TieN.IntUp (M p) l}))
  have hK : IsCompact Kset :=
    (hIL.prod (hIL.image MulOpposite.continuous_op)).prod (hIU.prod (hIU.image MulOpposite.continuous_op))
  have hcl : IsClosed (KP M p : Set (GG p)) :=
    ((isClosed_intLowSet M hRc.isClosed).preimage (Units.continuous_val.comp continuous_fst)).inter
      ((isClosed_intUpSet M hRc.isClosed).preimage
        (Units.continuous_val.comp (MulOpposite.continuous_unop.comp continuous_snd)))
  have hsub : (KP M p : Set (GG p)) ⊆ ι ⁻¹' Kset := by
    intro x hx
    have hx1 := ((mem_KP M).1 hx).1
    have hx2 := ((mem_KP M).1 hx).2
    have hy := (mem_KP M).1 ((KP M p).inv_mem hx)
    exact ⟨⟨hx1, _, hy.1, rfl⟩, hx2, _, hy.2, rfl⟩
  exact (hι.isCompact_preimage hK).of_isClosed_subset hcl hsub
end Formalism.L2.SG.Pf.ProdEP2Uni
