-- Prove2me | solution 1 for PositivityTheory.Groth.groth_of_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:39:50.649733+00:00
-- url     : https://prove2.me/submissions/bbe118da-3b0c-42b3-9bb8-11245ce08d31

import Mathlib
import Definitions.hex_01.hex_e3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassGlEqClass
import Definitions.hex_d7.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Definitions.hex_42.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_MulClassBasisRight
import Definitions.hex_74.hex_a8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleFold
import Definitions.hex_5c.hex_04.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleCast
import Definitions.hex_fc.hex_43.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriCoeFlattenDecW
import Definitions.hex_c1.hex_bd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_MultOne
import Definitions.hex_25.hex_b0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_JacquetFunctionalClass
import Definitions.hex_73.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_JhMultSegCl
import Definitions.hex_44.hex_98.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_AltSum
import Definitions.hex_d3.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
import Definitions.hex_00.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothOfCls
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_61.hex_68.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_one
import Theorems.hex_4b.hex_d4.Thm_PositivityTheory_Groth_altSum
import Theorems.hex_ea.hex_48.Thm_PositivityTheory_Groth_assoc
import Theorems.hex_ce.hex_96.Thm_PositivityTheory_Groth_comm
import Theorems.hex_10.hex_da.Thm_PositivityTheory_Groth_groth_of_steps
import Theorems.hex_98.hex_03.Thm_PositivityTheory_Groth_jCls
import Theorems.hex_94.hex_53.Thm_PositivityTheory_Groth_jSeg
import Theorems.hex_7d.hex_c1.Thm_PositivityTheory_Groth_mulCls
import Theorems.hex_f4.hex_9c.Thm_PositivityTheory_Groth_multOne
import Theorems.hex_49.hex_b2.Thm_PositivityTheory_Groth_one
import Theorems.hex_0b.hex_b5.Thm_PositivityTheory_Groth_prodList
import Theorems.hex_89.hex_83.Thm_PositivityTheory_Groth_tri
import Theorems.hex_a5.hex_ce.Thm_PositivityTheory_Groth_triAut
import Theorems.hex_29.hex_c1.Thm_PositivityTheory_Groth_uniTri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Groth
namespace PositivityTheory.Groth
theorem _root_.solution (H : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], Cls k) :
    GlobalTheory.Published.GrothendieckRingPolynomial := by
  refine groth_of_steps (fun k _ _ _ _ => ?_) triAut uniTri
  have hc := H k
  have hm := mulCls k
  have ha := assoc k hm
  have hco := comm k
  have ho := one k
  have hp := prodList k hm
  exact ⟨hc, hm, ha, hco, ho, hp, tri k hc, multOne k hc hm ha hco ho hp, jCls k, jSeg k, altSum k⟩
end PositivityTheory.Groth
