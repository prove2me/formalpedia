-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.aa_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:40:29.771618+00:00
-- url     : https://prove2.me/submissions/3ed230e7-f4c0-4d92-908b-6c56e0c23407

import Mathlib
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem
import Theorems.hex_3e.hex_c1.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_aa_ne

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
open Alg
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
theorem _root_.solution (a b c : Fin D.R.rS) : aaD D b * (aaD D a)⁻¹ * (aaD D a * (aaD D c)⁻¹) = aaD D b * (aaD D c)⁻¹ := by
  rw [mul_assoc, ← mul_assoc (aaD D a)⁻¹, inv_mul_cancel₀ (aa_ne a), one_mul]
end Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
