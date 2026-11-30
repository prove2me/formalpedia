-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CrxMa.gset_sub_OmZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:45.574885+00:00
-- url     : https://prove2.me/submissions/fd6a2e96-5e4f-4c08-a041-eaabbbb4680d

import Definitions.hex_00.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CanonicalPsiNeZeroOfPathBasis
import Definitions.hex_9a.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousMatrixLowerRightBlock
import Theorems.hex_c3.hex_d4.Thm_PositivityTheory_Rg_Sw_LVs_HolB_inG_mul
import Theorems.hex_88.hex_88.Thm_PositivityTheory_Rg_Sw_LVs_TC_inG_mul
import Theorems.hex_80.hex_fc.Thm_PositivityTheory_Rg_Sw_LVs_inG_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CrxMa
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt.CrxMa
theorem _root_.solution (hFz : FzHol) {Kg : Type} (ι : Kg → M2 n) (hιG : ∀ k, InG (ι k)) :
    GSet n ⊆ {x : M2 n | ∀ k, ι k * x ∈ DomZ n} :=
  fun _g hg k => (hFz n 0 0).2.1 (inG_mul (hιG k) hg)
end PositivityTheory.Rg.Sw.HSt.CrxMa
