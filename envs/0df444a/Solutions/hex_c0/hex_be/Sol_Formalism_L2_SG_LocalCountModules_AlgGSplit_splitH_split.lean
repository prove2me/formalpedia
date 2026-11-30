-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.AlgGSplit.splitH_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:36:51.881021+00:00
-- url     : https://prove2.me/submissions/eb315f51-2e15-44ce-b391-4f1b512ae2c3

import Definitions.hex_68.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_FormSplitP
import Definitions.hex_87.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondCoeffSecondIdempotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.AlgGSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
variable (hs : M.split = some g)
variable {T T' : F} {TT : M.R} {Zh Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Z Zσ Z₁ Z₂ Zσ₁ Zσ₂ : M.Mat (r + 1)}
namespace Formalism.L2.SG.LocalCountModules.AlgGSplit
theorem _root_.solution (h : GHyp M g T T' TT Zh Z Zσ) (v : DG g Zh T T') :
    ∃ l w : Fin (r + 1) → M.R,
      splitH hs h v = ((QuotientAddGroup.mk l : DD1 hs Z TT), (QuotientAddGroup.mk w : DD1 hs Zσ TT)) := by
  obtain ⟨l, hl⟩ := QuotientAddGroup.mk_surjective (splitH hs h v).1
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (splitH hs h v).2
  exact ⟨l, w, Prod.ext hl.symm hw.symm⟩
end Formalism.L2.SG.LocalCountModules.AlgGSplit
