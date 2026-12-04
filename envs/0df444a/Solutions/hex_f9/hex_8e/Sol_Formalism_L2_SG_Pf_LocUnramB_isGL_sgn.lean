-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.isGL_sgn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:50:06.789801+00:00
-- url     : https://prove2.me/submissions/1aabc979-d48b-4180-96e3-54eda3fbaf73

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_2a.hex_7d.Thm_P2M_Formalism_L2_SG_Pf_LocUnramB_permSign_mul_self__7db6ed58d4d5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.MainNotions.S.Lat
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution (p : PlF D) : IsGL (M p).R (LsDatumB.sgnP p) := by
  have hint : ∀ i j, LsDatumB.sgnP p i j ∈ (M p).R := fun i j => by
    unfold LsDatumB.sgnP
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _
    · exact Subring.zero_mem _
  exact ⟨hint, LsDatumB.sgnP p, hint, permSign_mul_self₂ p⟩
end Formalism.L2.SG.Pf.LocUnramB
