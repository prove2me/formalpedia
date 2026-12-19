-- Prove2me | solution 2 for CompanionTheory.RgGu.NR.jmTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:32:37.762643+00:00
-- url     : https://prove2.me/submissions/4cf0daf3-31a6-42e4-8368-2e7a313876b5

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Mathlib
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LocalLanglandsOfIrreducibleAdmissibleImports
import Definitions.hex_63.hex_55.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DualClassInvolutiveImports
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_ce.hex_fe.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_JacquetModuleThetaTwist
import Theorems.hex_db.hex_cf.Thm_CompanionTheory_RgGu_NR_JmTh_jm_congr
import Theorems.hex_65.hex_2d.Thm_CompanionTheory_RgGu_NR_JmTh_jacquet_module_theta_twist
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_10.hex_86.Thm_GlobalTheory_CompanionTheory_ThetaProd_dualRev_eq
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_T_local_langlands_of_irreducible_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.CompanionTheory.ThetaProd
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open JmTh
namespace CompanionTheory.RgGu.NR
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    GlobalTheory.BZSeg.JmTheta k := by
  intro N V _ _ π _ _ a b hd hd'
  have hA := GlobalTheory.CompanionTheory.BZCuspPair.irrAdm
  have hGK : GKLocal k := GlobalTheory.T.local_langlands_of_irreducible_admissible hA
  rw [jacquet_module_theta_twist hA hGK ![a, b] hd π]
  refine jm_congr ?_ _ _ π
  rw [dualRev_eq hA]
  funext i
  fin_cases i <;> rfl
end CompanionTheory.RgGu.NR
