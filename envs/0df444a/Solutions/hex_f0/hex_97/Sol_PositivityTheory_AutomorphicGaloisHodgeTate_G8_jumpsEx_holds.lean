-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.jumpsEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:59:06.981122+00:00
-- url     : https://prove2.me/submissions/3bf2adbb-3e44-4545-9c98-646e343239f9

import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_b2.hex_a3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpsExHolds
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_59.hex_f5.Thm_GlobalTheory_Pst_IsModel_exists_isJumpsAt
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual GlobalTheory.Pst
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution : JumpsEx := by
  intro E Ω _ _ _ _ _ l _ P AI hT Gw O _ _ _ Bw d r hc τ LL' τ' hτ
  obtain ⟨T⟩ := hT
  obtain ⟨L, r₁, hm, hcr⟩ := hc
  have := L.2
  have hd : Bw.IsdRE P L r₁ := by
    have h2 : Module.finrank ↥L.1 ↥(DdR (P.PD Bw.Kw) (Bw.repE L r₁)) =
        Module.finrank ℚ_[l] ↥Bw.Kw.1 * Module.finrank ↥L.1 (Fin d → ↥L.1) :=
      (GlobalTheory.Per.CrisDR.isDR_of_isCrys l P AI T Bw.Kw L (Fin d → ↥L.1) (Bw.repE L r₁) hcr).1
    rw [LocBridge.IsdRE, h2, Module.finrank_fin_fun]
  let τL : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L.1 := (IntermediateField.inclusion hm.1).comp
    ((LL'.1.val.comp τ').codRestrict Bw.LL.1.toSubalgebra fun x => Bw.LL_split _ x)
  have hτL : GlobalTheory.Pst.IsInduced Bw τ τL := fun x => hτ x
  exact GlobalTheory.Pst.IsModel.exists_isJumpsAt P hm hd hτL
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
