-- Prove2me | solution 1 for PoleLengthBounds.THs.mul_mem_J_smul_HK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:58:01.950268+00:00
-- url     : https://prove2.me/submissions/599f6533-1664-47a4-8ce2-f6b0c7b271b7

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Definitions.hex_d4.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorHasse
import Theorems.hex_74.hex_58.Thm_P2M_PoleLengthBounds_THs_smul_eq_mul__11ddbd34b006
import Theorems.hex_c6.hex_1f.Thm_PoleLengthBounds_THs_mul_mem_HK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
open PoleLengthBounds.THs
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
namespace PoleLengthBounds.THs
theorem _root_.solution {u : WeightFamilies.Wt D j} {z m : Lw X la G.w}
    (hz : z ∈ Jid X la G.w • HK X la G.w (wt0 D j)) (hm : m ∈ HK X la G.w u) :
    z * m ∈ Jid X la G.w • HK X la G.w u := by
  refine Submodule.smul_induction_on (p := fun z => z * m ∈ Jid X la G.w • HK X la G.w u) hz ?_ ?_
  · intro r hr n hn
    show (r • n) * m ∈ _
    rw [smul_eq_mul' G la, mul_assoc, ← smul_eq_mul' G la]
    exact Submodule.smul_mem_smul hr (mul_mem_HK G la hn hm)
  · intro x y hx hy
    show (x + y) * m ∈ _
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
end PoleLengthBounds.THs
