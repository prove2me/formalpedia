-- Prove2me | solution 1 for GlobalTheory.MemberModel.exists_ctx_dict_pkg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:05:22.5314+00:00
-- url     : https://prove2.me/submissions/38fcf253-83aa-46d0-ab87-36de1581d935

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingRuleTranslateStable
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemberDictionaryFramesOrthonormalUnit
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_f4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFiniteAdelicElementMarkingComponent
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_77.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemLevelKOfSameMarkAndFrame
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlagDomainModelsExponentsLevelM
import Definitions.hex_13.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointsAllNormalisationsFamilyUnif
import Definitions.hex_1d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUniformisationIsComplexUniformisation
import Definitions.hex_30.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArithmeticGroupCuspCentreLattice
import Definitions.hex_3c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMemberDictionaryContextGoodEmbedding
import Definitions.hex_b1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDictionaryByMarkingRule
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_1d.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_AdelLeftInvAndContinuous
import Theorems.hex_d3.hex_20.Thm_GlobalTheory_Member_Inhab_exists_ctx_ok_at_lift
import Theorems.hex_f2.hex_27.Thm_GlobalTheory_Member_PrincLevel_exists_levelK_and_nhds
import Theorems.hex_11.hex_f1.Thm_GlobalTheory_MemberModel_exists_pkgLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.MemberModel
theorem solution (D : D7) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ D.R.m) :
    ∃ (l : Level (hostOfRecord D)) (Xo : Moduli (datumW D j hj) l) (c : Coeff l) (σ : c.F →+* ℂ)
      (C : Ctx Xo c σ (D.sp.W j) (D.sp.W j).rank) (Kf : Subgroup (GA D (D.sp.W j))),
      C.OK ∧ 3 ≤ (D.sp.W j).rank ∧ 0 < C.F.n ∧ IsLevelK (D.sp.W j) l.M Kf ∧
      ∃ un dict mu, C.IsDict dict ∧ PkgLaws (D.sp.W j) C.hr C.ι Kf 1 (C.unf un) dict mu C.x₀ := by
  obtain ⟨l, Xo, c, σ, C, hC, h3, hn, -⟩ := GlobalTheory.Member.Inhab.exists_ctx_ok_at_lift D j hj
  obtain ⟨⟨Kf, hK⟩, -⟩ := GlobalTheory.Member.PrincLevel.exists_levelK_and_nhds D (D.sp.W j) l.M
  obtain ⟨un, dict, mu, h1, -, h2⟩ := exists_pkgLaws D _ _ l Xo c σ _ _ C hC Kf hK 1
    ⟨continuous_const, fun _ => rfl⟩ (fun _ => rfl)
  exact ⟨l, Xo, c, σ, C, Kf, hC, h3, hn, hK, un, dict, mu, h1, h2⟩
