-- Prove2me | solution 1 for Formalism.L2.Ker.hwB_xiB_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:07:33.907251+00:00
-- url     : https://prove2.me/submissions/70e093d4-24d0-4df2-ba6c-166f5551dd1b

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_fa.hex_97.Thm_Formalism_L2_Ker_hwB_euler
import Theorems.hex_42.hex_60.Thm_Formalism_BranchingDeterminantCap_bm_xi_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {n : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (lam sg : Fin n → ℕ) (hIL : Formalism.BranchingDeterminantCap.bmIL lam sg) (a : Fin n) :
    rE K (n + 1) n a.castSucc a.castSucc (Formalism.BranchingDeterminantCap.xiB K lam sg) = (sg a : K) • Formalism.BranchingDeterminantCap.xiB K lam sg := by
  have e : Formalism.BranchingDeterminantCap.bmRho lam sg a.castSucc = sg a := by
    unfold Formalism.BranchingDeterminantCap.bmRho
    rw [dif_pos (show (a.castSucc).val < n from a.2)]
    rfl
  rw [hwB_euler a.castSucc _ _ (Formalism.BranchingDeterminantCap.bm_xi_row (R := K) lam sg hIL), e]
end Formalism.L2.Ker
