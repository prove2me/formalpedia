-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.XS_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:14:45.181153+00:00
-- url     : https://prove2.me/submissions/f687ea95-8d57-47d5-9dff-89bec1dc1bf5

import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Theorems.hex_79.hex_f8.Thm_Formalism_L2_SG_Pf_Cnt_R3_Nd_ne
import Theorems.hex_9d.hex_b4.Thm_Formalism_L2_SG_Pf_Cnt_R3_Nd_mul_mem
import Theorems.hex_15.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_R3_smulO
import Theorems.hex_bf.hex_2d.Thm_Formalism_L2_SG_Pf_Cnt_R3_xs_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T : D.host.E} (F : FlagG (VS D) D.R.rS T)
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution : (XS D F).FG := by
  refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun a : Fin D.R.rS =>
    (algebraMap (𝓞 D.host.E) D.host.E ((Nd D ^ (D.R.rS - a) : ℕ) : 𝓞 D.host.E))⁻¹ • F.e a)) ?_
  intro y hy
  refine xs_gen D F hy _ fun a x hx => ?_
  obtain ⟨o, ho⟩ := Nd_mul_mem D a hx
  have hN : algebraMap (𝓞 D.host.E) D.host.E ((Nd D ^ (D.R.rS - a) : ℕ) : 𝓞 D.host.E) ≠ 0 := by
    rw [map_natCast]; exact_mod_cast pow_ne_zero _ (Nd_ne D)
  have : x • F.e a = o • ((algebraMap (𝓞 D.host.E) D.host.E ((Nd D ^ (D.R.rS - a) : ℕ) : 𝓞 D.host.E))⁻¹ • F.e a) := by
    rw [smulO, smul_smul, ho, mul_comm, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end Formalism.L2.SG.Pf.Cnt.R3
