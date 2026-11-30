-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.cong_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:16:51.547075+00:00
-- url     : https://prove2.me/submissions/00fb8da0-5ecf-498a-9b66-fe4ed1ccf78a

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_4a.hex_11.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mul_id
import Theorems.hex_c0.hex_c2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SE
import Theorems.hex_57.hex_3d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SR
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 : Fin r → VA I) (z0 : VA I) (bw : Fin k → VA I)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution {x y : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x)
    (hcy : K2cong I g e0 z0 bw y) : K2cong I g e0 z0 bw (x * y) := by
  unfold K2cong at hcx hcy ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hcx
  obtain ⟨hy1, hy2, hy3⟩ := hcy
  refine ⟨fun a => ?_, ?_, fun i => ?_⟩
  · show _ ∈ Mo I g _
    rw [mul_id]
    exact add_mem (SE I g e0 hx hx1 a.1 _ (hy1 a)) (hx1 a)
  · show _ ∈ Mo I g _
    rw [mul_id]
    exact add_mem (SR I g e0 hx hx1 _ hy2) hx2
  · show _ ∈ Mo I g _
    rw [mul_id]
    exact add_mem (SB I g e0 bw hx hx1 hx3 i.1 _ (hy3 i)) (hx3 i)
end Formalism.L2.SG.Pf.unitaryCongruence
