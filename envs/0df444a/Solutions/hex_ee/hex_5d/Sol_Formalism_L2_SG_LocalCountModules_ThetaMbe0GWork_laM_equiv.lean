-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.laM_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:16:11.451106+00:00
-- url     : https://prove2.me/submissions/1156d9d1-5cc6-4f3f-b106-513bc67a0554

import Definitions.hex_a6.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientEqZeroIff
import Definitions.hex_d2.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LaGLinApply
import Theorems.hex_86.hex_b7.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laM_mk
import Theorems.hex_79.hex_8c.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_kap_common
import Theorems.hex_4d.hex_83.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laG_b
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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hs : M.split = some g) (T T' : F) (Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (Z₁ Z₂ : M.Mat (r + 1)) (hZ₁ : Z₁.Z.map M.R.subtype = HermSp.ZZplusOf M Zh₁ T T')
    (hZ₂ : Z₂.Z.map M.R.subtype = HermSp.ZZplusOf M Zh₂ T T') (hu₁ : IsUnit Zh₁.det) (hu₂ : IsUnit Zh₂.det)
    (hK : KapEq Zh₁ Zh₂) (γ : MbMod Z₁.Z →ₗ[M.R] MbMod Z₂.Z) (hb : γ (bCls Z₁.Z) = bCls Z₂.Z)
    (m : MbMod Z₁.Z) :
    laM Zh₂ T T' Z₂ hZ₂ (unit_zzm hs Zh₂ T T' hu₂) (γ m) = laM Zh₁ T T' Z₁ hZ₁ (unit_zzm hs Zh₁ T T' hu₁) m := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hb' : ∀ (Z : M.Mat (r + 1)) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
      (hZ : Z.Z.map M.R.subtype = HermSp.ZZplusOf M Zh T T') (hu : IsUnit Zh.det),
      laM Zh T T' Z hZ (unit_zzm hs Zh T T' hu) (bCls Z.Z) = 1 - tau0 g T T' * kapR (ZZm g Zh T T') := by
    intro Z Zh hZ hu
    rw [bCls, col_eq_mulVec, laM_mk, laG_b Zh T T' Z hZ (unit_zzm hs Zh T T' hu)]
  apply (det_unit Z₁).mul_left_cancel
  have e1 := congrArg (laM Zh₂ T T' Z₂ hZ₂ (unit_zzm hs Zh₂ T T' hu₂)) (congrArg γ (det_smul_mk Z₁ v))
  have e2 := congrArg (laM Zh₁ T T' Z₁ hZ₁ (unit_zzm hs Zh₁ T T' hu₁)) (det_smul_mk Z₁ v)
  rw [map_smul, map_smul, map_smul, hb, map_smul, hb' Z₂ Zh₂ hZ₂ hu₂, Subring.smul_def, Subring.smul_def,
    smul_eq_mul, smul_eq_mul] at e1
  rw [map_smul, map_smul, hb' Z₁ Zh₁ hZ₁ hu₁, Subring.smul_def, Subring.smul_def, smul_eq_mul,
    smul_eq_mul] at e2
  rw [e1, e2, kap_common hs T T' Zh₁ Zh₂ hu₁ hu₂ hK]
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
