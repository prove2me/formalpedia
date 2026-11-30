-- Prove2me | Theorems.hex_19.hex_a1.Thm_Formalism_MainNotions_UnusedSlot33_family_finite_order_holds
-- name    : Formalism.MainNotions.UnusedSlot33.family_finite_order_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:50:56.423031+00:00
-- url     : https://prove2.me/theorems/19a1b122-b72e-5f6c-a8f7-39500d720399
-- title:
--   Unused Slot33: family finite order holds
-- statement:
--   The Unused Slot33 construction uses the family finite order holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/DivisionRationalLattice.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/DivisionRationalLattice.lean#L17-L18

import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_e3.hex_8e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PairwiseIndependenceComplementHolds
import Definitions.hex_0d.hex_c4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdAd
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33

theorem Formalism.MainNotions.UnusedSlot33.family_finite_order_holds {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, division_rows_rational_lattice (Fm.D x i) := by sorry
