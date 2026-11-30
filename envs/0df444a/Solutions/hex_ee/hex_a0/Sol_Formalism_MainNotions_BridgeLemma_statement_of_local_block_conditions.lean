-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.statement_of_local_block_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:26:25.38413+00:00
-- url     : https://prove2.me/submissions/93c49cc4-d5a9-44e4-868b-02af2f38955e

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_9c.hex_ee.Thm_Formalism_MainNotions_BridgeLemma_block_condition_iff_fourth_clause
import Theorems.hex_ac.hex_56.Thm_Formalism_MainNotions_BridgeLemma_G1root_of_agree
import Theorems.hex_2f.hex_1c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_lattice_statement_of_root_gram_blocks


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
theorem _root_.solution {Y : TermTie D} (X : TermLocs D Y) (cN : D.what₂.Word → D.what₂.Word → ℝ)
    (h6 : adm6 D) (h7 : adm7 D)
    (h : 4 * D.R.rS + 8 ≤ D.R.k →
      ∃ (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
        (hA : ∀ p, Agree δ M p), G2 δ M (X δ M hA) cN ∧
        (∀ m s, 1 ≤ s → m + s ≤ D.R.rS + 1 → LocalModelsAtRemainingPrimes δ M m s)) : aux₃ D X cN := by
  refine lattice_statement_of_root_gram_blocks X cN fun hk => ?_
  obtain ⟨δ, M, hA, h2, h3⟩ := h hk
  exact ⟨δ, M, hA, G1root_of_agree δ M hA, h2, fun m s hs hm => (block_condition_iff_fourth_clause δ M hA h6 h7 m s).2 (h3 m s hs hm)⟩
end Formalism.MainNotions.BridgeLemma
