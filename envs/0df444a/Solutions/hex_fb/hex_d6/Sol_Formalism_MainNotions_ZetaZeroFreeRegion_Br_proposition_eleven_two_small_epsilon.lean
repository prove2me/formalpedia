-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.proposition_eleven_two_small_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:35:48.274978+00:00
-- url     : https://prove2.me/submissions/0bd2ab72-2216-4929-aab6-f0f6e4a75048

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_4c.hex_75.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_proposition_eleven_two_along_family
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
variable (D : D7)
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution (Fm : DFamP) (ε0 : ℝ) (h5 : FamilyPropTwoSix Fm ε0) (h6 : FamilyCharacterSumBounds Fm ε0) (hS : SizesFe Fm ε0)
    (C : ℝ) (hC : 0 < C) (hT : TOPF Fm ε0 C) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 52) (h : ε < ε0) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Conclusion2 x ε (C + 3) := by
  obtain ⟨c, x5, hc, -, H5⟩ := h5 ε h0 h1 h
  obtain ⟨CL, x6, -, -, H6⟩ := h6 ε h0 h1 h
  obtain ⟨xS, -, HS⟩ := hS ε h0 h1 h (ε / 4) (by positivity)
  obtain ⟨xT, -, HT⟩ := hT ε h0 h1 h
  exact proposition_eleven_two_along_family h0 (Fm ε h0 h1) C c CL hC.le hc ⟨x5, H5⟩ ⟨x6, H6⟩ ⟨xS, HS⟩ ⟨xT, HT⟩
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
