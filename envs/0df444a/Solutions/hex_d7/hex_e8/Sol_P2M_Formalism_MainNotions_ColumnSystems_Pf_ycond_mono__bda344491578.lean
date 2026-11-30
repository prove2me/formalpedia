-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_ycond_mono__bda344491578
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:04:14.680405+00:00
-- url     : https://prove2.me/submissions/5970b250-9cf4-4eea-a144-dba65ee06660

import Definitions.hex_bc.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SrcHalf
import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {K : Type*} [CommRing K] {N r : ℕ} [NeZero r] (LL : ChainLetters N) (j : ℕ) {M M' : WithTop ℤ}
    (h : M' ≤ M) : YCond K (r := r) LL j M' ≤ YCond K (r := r) LL j M := by
  unfold YCond
  apply sSup_le_sSup
  rintro S ⟨hS1, hS2⟩
  refine ⟨le_trans hS1 ?_, hS2⟩
  intro x hx
  rw [MvPolynomial.mem_restrictSupport_iff] at hx ⊢
  exact fun m hm => le_trans (hx hm) h
end Formalism.MainNotions.ColumnSystems.Pf
