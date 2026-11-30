-- Prove2me | Theorems.hex_14.hex_0c.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_finrank_G
-- name    : PositivityTheory.Xgn.KernelRankAlgebraic.finrank_G
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:24.224801+00:00
-- url     : https://prove2.me/theorems/140c8794-d892-4013-86ab-0f6bad2cd34b
-- title:
--   Kernel Rank Algebraic: finrank G
-- statement:
--   The Kernel Rank Algebraic construction uses the finrank G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelRankAlgebraicBound.lean#L95-L104

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic

theorem PositivityTheory.Xgn.KernelRankAlgebraic.finrank_G {k A W : Type} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] [FiniteDimensional k W]
    (t : A) (r : ℕ) (α : k)
    (hch : (Algebra.lsmul k k W t : Module.End k W).charpoly =
      (Algebra.lsmul k k A t : Module.End k A).charpoly ^ r) :
    Module.finrank k (Module.End.maxGenEigenspace (Algebra.lsmul k k W t) α) =
      r * Module.finrank k (Module.End.maxGenEigenspace (Algebra.lsmul k k A t) α) := by sorry
