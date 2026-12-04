-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.rowLoopsF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:43:35.431406+00:00
-- url     : https://prove2.me/submissions/f23c4a26-eaca-437b-91ee-a8656dc24fb3

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_ff.hex_85.Thm_Formalism_L2_SG_LoopTieOf_classS_le
import Theorems.hex_d0.hex_3e.Thm_Formalism_L2_SG_LoopTieOf_classOne_le
import Theorems.hex_b9.hex_88.Thm_Formalism_L2_SG_LoopTieOf_gam_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Yt : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' C1)
  (Cc : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConcAt (Fm.D x i) (At x hx i))
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (hFo : ∀ x, Fm.x1 < x → ∀ (i : Fm.Ix x) u, UnitaryVolumeMass.FormAt (Fm.D x i) u)
    (hR : Formalism.MainNotions.BridgeLemma.RowsF Fm C1 At Yt) : RowLoopsF Fm At Cc := by
  intro Cg cb Cu cT CT C0 A
  obtain ⟨C₀, hC₀⟩ := hR Cg cb Cu cT CT C0 A
  refine ⟨C₀, fun C hC => ?_⟩
  obtain ⟨x0, hx0⟩ := hC₀ C hC
  refine ⟨x0, fun x hx i => ?_⟩
  intro hx1 u u' hH
  obtain ⟨hn, hd, h1⟩ := hx0 x hx i hx1 u u' hH
  refine ⟨fun s h2 hk => ?_, ?_⟩
  · exact gam_mul_le (Cc x hx1 i).gam (Yt x hx1 i u u') (hFo x hx1 i u)
      (classS_le (At x hx1 i) (Cc x hx1 i).jt (Cc x hx1 i).wr (Cc x hx1 i).fc (Yt x hx1 i u u') C hn hd s h2 hk)
  · exact gam_mul_le (Cc x hx1 i).gam (Yt x hx1 i u u') (hFo x hx1 i u)
      (classOne_le (At x hx1 i) (Cc x hx1 i).jt (Cc x hx1 i).wr (Cc x hx1 i).fc (Yt x hx1 i u u') C h1)
end Formalism.L2.SG.LoopTieOf
