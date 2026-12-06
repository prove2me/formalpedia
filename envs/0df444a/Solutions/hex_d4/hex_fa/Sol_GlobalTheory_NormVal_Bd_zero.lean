-- Prove2me | solution 1 for GlobalTheory.NormVal.Bd.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:45:47.595222+00:00
-- url     : https://prove2.me/submissions/d8bc58a0-eec7-43f5-b2a9-4f38eff03a92

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_38.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariantStatement
import Definitions.hex_d9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresentaStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizesStatement
import Definitions.hex_33.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBoundStatement
import Definitions.hex_b1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairNormPadicValuationBound
import Theorems.hex_27.hex_19.Thm_GlobalTheory_NormVal_lamC_of_mem
import Theorems.hex_d7.hex_2c.Thm_Formalism_L2_KerInert_ISd_lamC_of_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormVal
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.NormVal
namespace Bd
theorem _root_.solution {r : ℝ} (hr : 0 ≤ r) : Bd p r 0 := by
  refine ⟨zero_mem _, fun lam => ?_⟩
  rw [lamC_of_mem lam (zero_mem _)]
  have : (⟨0, zero_mem _⟩ : Qbar) = 0 := rfl
  rw [this, map_zero, norm_zero]
  exact hr
end Bd
end GlobalTheory.NormVal
