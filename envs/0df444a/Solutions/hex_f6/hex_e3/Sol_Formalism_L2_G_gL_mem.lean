-- Prove2me | solution 1 for Formalism.L2.G.gL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:39.919263+00:00
-- url     : https://prove2.me/submissions/039e14a9-0a33-4168-943c-f022c35742d8

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_90.hex_12.Thm_Formalism_L2_G_mem_Oc
import Theorems.hex_0b.hex_d4.Thm_Formalism_L2_G_gO_mem
import Theorems.hex_19.hex_2f.Thm_Formalism_L2_G_gL_algO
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
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable (n : ℕ)
variable {p n}
namespace Formalism.L2.G
theorem _root_.solution (L : IntermediateField (KO p n) (Om p n)) {x : L} (hx : IsIntegral (OO p n) x) : gL L x ∈ Oc p := by
  obtain ⟨f, hfm, hf⟩ := hx
  rw [mem_Oc]
  have hcomp : (gL L).comp (algebraMap (OO p n) L) = gO p n := RingHom.ext fun z => gL_algO L z
  have hroot : Polynomial.eval₂ (gO p n) (gL L x) f = 0 := by
    rw [← hcomp, ← Polynomial.hom_eval₂, hf, map_zero]
  let g : OO p n →+* integralClosure (WW p) (Kc p) :=
    (gO p n).codRestrict (integralClosure (WW p) (Kc p)) fun z => (mem_integralClosure_iff _ _).2 ((mem_Oc p _).1 (gO_mem p n z))
  have hA : IsIntegral (integralClosure (WW p) (Kc p)) (gL L x) := by
    refine ⟨f.map g, hfm.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    have hg : (algebraMap (integralClosure (WW p) (Kc p)) (Kc p)).comp g = gO p n := RingHom.ext fun z => rfl
    rw [hg, hroot]
  exact isIntegral_trans _ hA
end Formalism.L2.G
