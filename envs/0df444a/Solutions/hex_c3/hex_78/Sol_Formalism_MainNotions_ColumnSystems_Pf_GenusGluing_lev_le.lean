-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.lev_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:06:55.477504+00:00
-- url     : https://prove2.me/submissions/a6c20286-9e23-4ccb-9ac6-52124eaa761e

import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Theorems.hex_fd.hex_53.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_posS_zero
import Theorems.hex_08.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_posS_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution (hp : 0 < X.p) (hG : segG X.TT j ≤ X.G') (i : Fin (2 * segS X.TT j + 1 + 1)) :
    X.p ^ (zS X j - posS X j i).toNat ≤ X.p ^ X.G' := by
  refine Nat.pow_le_pow_right hp ?_
  have h0 : posS X j 0 ≤ posS X j i := posS_mono X j (Fin.zero_le _)
  rw [posS_zero] at h0
  unfold zS
  omega
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
