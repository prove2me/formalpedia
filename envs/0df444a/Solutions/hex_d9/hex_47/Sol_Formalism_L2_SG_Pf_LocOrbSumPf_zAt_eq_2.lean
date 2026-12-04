-- Prove2me | solution 2 for Formalism.L2.SG.Pf.LocOrbSumPf.zAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:54:28.668145+00:00
-- url     : https://prove2.me/submissions/05f4878d-5335-43b4-a30c-e3359ea364f6

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Theorems.hex_8f.hex_a7.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_uLow_last
import Theorems.hex_d3.hex_c7.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_uUp_last
import Theorems.hex_3d.hex_53.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mul_shM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp} {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)}
    {a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)} (hmat : a.mat = modMat δ T T' p w + shM δ T T' p w)
    (xy : (Loc.IL (D.R.rS + 1) → (D.s.atP p).Ep) × (Loc.IN a → (D.s.atP p).Ep)) :
    zAt a xy = Loc.uLow xy.1 * modMat δ T T' p w * Loc.uUp a xy.2 + shM δ T T' p w := by
  unfold zAt
  rw [hmat, mul_add, add_mul, mul_shM _ _ (uLow_last xy.1) (uUp_last a xy.2)]
end Formalism.L2.SG.Pf.LocOrbSumPf
