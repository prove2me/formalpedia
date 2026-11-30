-- Prove2me | solution 1 for P2M_GlobalTheory_ThetaPar_Chord_lamC_coe__049a750b1ae0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:23:29.379057+00:00
-- url     : https://prove2.me/submissions/1e11c669-99f6-445c-8426-4b3044c0a5cc

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassCurvePointOfLatticeAddOfGeneric
import Definitions.hex_79.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelChordLawSumAndDifference
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar GlobalTheory.ThetaPar.Chord
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ThetaPar.Chord
theorem _root_.solution (lam : Qbar →+* ℂ_[p]) (x : Qbar) : lamC lam (x : ℂ) = lam x := by
  unfold lamC
  rw [dif_pos x.2]
end GlobalTheory.ThetaPar.Chord
