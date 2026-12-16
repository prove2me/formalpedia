-- Prove2me | solution 1 for GlobalTheory.T.sum_valuation_log_le_log_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:51:02.881122+00:00
-- url     : https://prove2.me/submissions/6a64d81f-2ffb-4485-8d31-ff9a87156b1e

import Mathlib
import Definitions.hex_7a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminant
import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_ff.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminantStatement
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_9e.hex_c4.Thm_GlobalTheory_PlaceBd_sum_vDiff_mul_log_le_log_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
    ∑ p ∈ T, vDiff D.host.E p * Real.log p ≤ Real.log D.host.rdE := by
  first | exact @GlobalTheory.PlaceBd.sum_vDiff_mul_log_le_log_rdE | exact GlobalTheory.PlaceBd.sum_vDiff_mul_log_le_log_rdE | (intros; apply GlobalTheory.PlaceBd.sum_vDiff_mul_log_le_log_rdE <;> assumption)
end _root_.GlobalTheory.T
