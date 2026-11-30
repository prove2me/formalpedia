-- Prove2me | solution 1 for GlobalTheory.OddRank.ev_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:39:00.229169+00:00
-- url     : https://prove2.me/submissions/86fdba0d-d899-4a0a-989b-f0b8b120e258

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_9f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitPart
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmul
import Definitions.hex_2f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneScalarAvoidingMatrixEigenvalues
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixed
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfEquivariant
import Definitions.hex_78.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexImageOneSubComplexLinearEquiv
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexNeZeroOfMoves
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeIndex
import Definitions.hex_c9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSqNormEmbT
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlaces
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetRationalMatrixTwoSidedMulEqProdEmbeddings
import Definitions.hex_c0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalMatrixMulThetaLattices
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertPrimeOrderParitySignRadicalIntegralForm
import Theorems.hex_8d.hex_e2.Thm_GlobalTheory_InertParity_FiniteOrder_ev_card_and_sgn_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.OddRank
open GlobalTheory.VacuumScalar GlobalTheory.NormSum.VacMove
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.OddRank
theorem _root_.solution {n : ℕ} {L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (h : idx D L ≠ 0) : Ev D (idx D L) := by
  haveI : Finite (stdL D n ⧸ Submodule.comap (stdL D n).subtype L) := Nat.finite_of_card_ne_zero h
  exact (GlobalTheory.InertParity.FiniteOrder.ev_card_and_sgn_card D _).1
end GlobalTheory.OddRank
