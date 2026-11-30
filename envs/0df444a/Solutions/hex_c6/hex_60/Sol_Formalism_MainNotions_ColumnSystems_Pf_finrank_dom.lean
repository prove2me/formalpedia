-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.finrank_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:42.902743+00:00
-- url     : https://prove2.me/submissions/5e3d4cc6-54ea-4c70-bbfd-9e11565e5caf

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_8b.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegLow
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Theorems.hex_3d.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_card_xi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r] (D : BlockData N)
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : Module.finrank (KK O) (∀ i : ↥(IF (r := r) D), ↥(Yx (O := O) D i.1)) =
    ∑ x ∈ Lv D, Module.finrank (KK O) (Yjt (KK O) (r := r) (D.lettersAt x.1 x.2) D.T.J D.T.thr) *
      sdXi r (D.B - x.2) := by
  rw [Module.finrank_pi_fintype]
  rw [Finset.sum_coe_sort (IF (r := r) D) (fun i => Module.finrank (KK O) (Yx (O := O) D i))]
  unfold IF
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ _s ∈ Finset.Nat.antidiagonalTuple r (D.B - x.2),
    Module.finrank (KK O) (Yjt (KK O) (r := r) (D.lettersAt x.1 x.2) D.T.J D.T.thr) = _
  rw [Finset.sum_const, smul_eq_mul, mul_comm, card_xi _ _ (NeZero.ne r)]
end Formalism.MainNotions.ColumnSystems.Pf
