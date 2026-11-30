-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.global_condition_of_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:06:01.92197+00:00
-- url     : https://prove2.me/submissions/cdde68e1-2c95-4abe-b017-8541d12aa842

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_16.hex_9a.Thm_Formalism_MainNotions_BridgeLemma_isDiffGen_of_agree
import Theorems.hex_33.hex_89.Thm_Formalism_MainNotions_BridgeLemma_global_condition_of_local_agreement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (h6 : adm6 D) (h7 : adm7 D) (i : ℕ) (hi : i ≤ D.R.rS + 1) : G4 δ M i :=
  global_condition_of_local_agreement δ M hA (isDiffGen_of_agree δ M hA h6 h7) i hi
end Formalism.MainNotions.BridgeLemma
