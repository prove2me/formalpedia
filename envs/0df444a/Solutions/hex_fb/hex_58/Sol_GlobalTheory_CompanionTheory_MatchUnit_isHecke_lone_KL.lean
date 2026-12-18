-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchUnit.isHecke_lone_KL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:35:31.092344+00:00
-- url     : https://prove2.me/submissions/93e4568d-8e1b-422e-b055-09acf510d6f4

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Definitions.hex_d3.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSphNe
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_fb.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermHeckeFormula
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportTj
import Definitions.hex_70.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingUnitOf
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d2.hex_6a.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_KL
import Theorems.hex_7d.hex_bb.Thm_GlobalTheory_CompanionTheory_SphLine_isCompact_KL
import Theorems.hex_19.hex_1e.Thm_GlobalTheory_CompanionTheory_UnitaryWord_lone_KL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchUnit
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.MatchUnit
theorem _root_.solution (hE : Unr E) {w : Pl E} : IsHecke (KL n w) (lone (KL n w)) := by
  rw [GlobalTheory.CompanionTheory.UnitaryWord.lone_KL]
  refine ⟨HasCompactSupport.intro (GlobalTheory.CompanionTheory.SphLine.isCompact_KL hE n w) fun x hx =>
    Set.indicator_of_notMem hx _, fun k hk x => ?_⟩
  have h1 : k * x ∈ KL n w ↔ x ∈ KL n w := Subgroup.mul_mem_cancel_left _ hk
  have h2 : x * k ∈ KL n w ↔ x ∈ KL n w := Subgroup.mul_mem_cancel_right _ hk
  unfold GlobalTheory.CompanionTheory.UnitaryWord.unitFn
  by_cases hx : x ∈ KL n w
  · exact ⟨by rw [Set.indicator_of_mem (show k * x ∈ (KL n w : Set _) from h1.2 hx),
      Set.indicator_of_mem (show x ∈ (KL n w : Set _) from hx)]; rfl,
      by rw [Set.indicator_of_mem (show x * k ∈ (KL n w : Set _) from h2.2 hx),
      Set.indicator_of_mem (show x ∈ (KL n w : Set _) from hx)]; rfl⟩
  · exact ⟨by rw [Set.indicator_of_notMem (show k * x ∉ (KL n w : Set _) from fun h => hx (h1.1 h)),
      Set.indicator_of_notMem (show x ∉ (KL n w : Set _) from hx)],
      by rw [Set.indicator_of_notMem (show x * k ∉ (KL n w : Set _) from fun h => hx (h2.1 h)),
      Set.indicator_of_notMem (show x ∉ (KL n w : Set _) from hx)]⟩
end GlobalTheory.CompanionTheory.MatchUnit
