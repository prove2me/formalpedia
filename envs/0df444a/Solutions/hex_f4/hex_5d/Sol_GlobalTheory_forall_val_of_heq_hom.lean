-- Prove2me | solution 1 for GlobalTheory.forall_val_of_heq_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:27:59.370094+00:00
-- url     : https://prove2.me/submissions/aacf9b4d-008d-49db-9ee9-2031ddc34284

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_cf.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumPeriodIdealFgAndSelfDualStatement
import Definitions.hex_bd.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralOffPrimesMatrixStepEntryDataStatement
import Definitions.hex_b9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrecedingStepDatumIntegralAwayFromLevelsStatement
import Definitions.hex_02.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDataIntegralAwayFromLevelsStatement
import Definitions.hex_3a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumPeriodLatticeIdealFgOfHeckeCharacters
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E : Type} [Field E] {a b b' : ℕ} (hb : b = b') (P : ℂ → Prop)
    {f : HomE E a b → ℂ} {g : HomE E a b' → ℂ} (h : HEq f g) (hg : ∀ x, P (g x)) : ∀ x, P (f x) := by
  subst hb
  rw [eq_of_heq h]
  exact hg
end GlobalTheory
