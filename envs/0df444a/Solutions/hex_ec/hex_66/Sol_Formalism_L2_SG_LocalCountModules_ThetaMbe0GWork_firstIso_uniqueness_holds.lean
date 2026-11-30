-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstIso_uniqueness_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:00.696673+00:00
-- url     : https://prove2.me/submissions/7fa32ce7-5340-4b51-8fe2-abb0f6f64fb5

import Definitions.hex_b9.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstIsoLinear
import Definitions.hex_6c.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_SelfDualLatticesOneOrbit
import Theorems.hex_ee.hex_5d.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laM_equiv
import Theorems.hex_86.hex_b7.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laM_mk
import Theorems.hex_c0.hex_80.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mk_eq_of
import Theorems.hex_d5.hex_6b.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_unit_zzm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution : FirstIsometryUniqueness := by
  intro F _ _ _ E _ _ _ _ M g hs r T T' TT Zh₁ Zh₂ Z₁ Z₂ Zσ₁ Zσ₂ H₁ H₂ hK θ γ γ' hγ hγ'
  obtain ⟨-, -, hTT, hZ₁, -, hu₁, -⟩ := H₁
  obtain ⟨-, -, -, hZ₂, -, hu₂, hG₂⟩ := H₂
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (γ.1 (Submodule.Quotient.mk v))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (γ'.1 (Submodule.Quotient.mk v))
  rw [← ha, ← hb]
  refine mk_eq_of hs T T' TT hTT Zh₂ Z₂ hZ₂ hu₂ hG₂ ?_ ?_
  · rw [← hγ v a ha.symm, ← hγ' v b hb.symm]
  · rw [← laM_mk Zh₂ T T' Z₂ hZ₂ (unit_zzm hs Zh₂ T T' hu₂), ← laM_mk Zh₂ T T' Z₂ hZ₂ (unit_zzm hs Zh₂ T T' hu₂),
      ha, hb]
    show laM Zh₂ T T' Z₂ hZ₂ _ (γ.1.toLinearMap _) = laM Zh₂ T T' Z₂ hZ₂ _ (γ'.1.toLinearMap _)
    rw [laM_equiv hs T T' Zh₁ Zh₂ Z₁ Z₂ hZ₁ hZ₂ hu₁ hu₂ hK _ γ.2.1,
      laM_equiv hs T T' Zh₁ Zh₂ Z₁ Z₂ hZ₁ hZ₂ hu₁ hu₂ hK _ γ'.2.1]
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
