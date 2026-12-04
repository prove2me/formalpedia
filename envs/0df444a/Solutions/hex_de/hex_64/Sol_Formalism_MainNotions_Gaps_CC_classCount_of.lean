-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.classCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:58.901732+00:00
-- url     : https://prove2.me/submissions/4112781a-07ef-4257-8058-da34900c48ad

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_fd.hex_fc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCount
import Theorems.hex_97.hex_6a.Thm_Formalism_MainNotions_Gaps_CC_Kstd_le
import Theorems.hex_48.hex_96.Thm_Formalism_MainNotions_Gaps_CC_stabTriv_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.StandardLattice Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ} (P : Par F E k)
variable [StarRing E]
namespace Formalism.MainNotions.Gaps.CC
theorem _root_.solution (f : ℕ) (S : P.Splits) (hfib : FibCount) (hidx : IdxOK P f) (hfin : KFinite P.σ P.J)
    (hmass : MassSum P.σ P.J) (hstab : P.StabTriv) (hne : (P.U S).relIndex (Kstd P.σ P.J) ≠ 0) :
    (Nat.card (P.Cls S) : ℝ) =
      Formalism.HermitianLatticesTheory.mass (stdForm E k) (stdLat E k) * (idxColLoc (P.gp 0) k ^ f * idxColLoc (P.gp 1) k ^ f) *
        ((P.T : ℝ) ^ k - 1) ^ f := by
  have hrel : ((P.U S).subgroupOf P.GA).relIndex (KstdG P.σ P.J) = (P.U S).relIndex (Kstd P.σ P.J) :=
    Subgroup.relIndex_subgroupOf (Kstd_le P)
  have h := hfib P.GA (GamG P.σ P.J) ((P.U S).subgroupOf P.GA) (KstdG P.σ P.J)
    (Subgroup.comap_mono (hidx S).1) (by rw [hrel]; exact hne) hfin.1 hfin.2 (stabTriv_sub P hstab S)
    Quotient.out (DoubleCoset.out_eq' _ _)
  rw [h, hrel, (hidx S).2, ← hmass Quotient.out (DoubleCoset.out_eq' _ _)]
  ring
end Formalism.MainNotions.Gaps.CC
