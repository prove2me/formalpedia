-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumB.hasSum_of_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:41:30.010054+00:00
-- url     : https://prove2.me/submissions/fe68fb00-b776-4abb-9ce1-8910bfa37ed8

import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_44.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumB
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumB
open scoped BigOperators
open Classical
namespace Formalism.L2.SG.LsDatumB
theorem _root_.solution {P G : Type*} [Finite P] (c : P → ℂ) (cls : P → G) (F : G → ℂ)
    (hF : ∀ g, HasSum (fun x : {x : P // cls x = g} => c x.1) (F g)) {s : ℂ} (hs : HasSum F s) :
    HasSum c s := by
  haveI := Fintype.ofFinite P
  have h1 : HasSum c (∑ x, c x) := hasSum_fintype c
  have h2 := h1.tsum_fiberwise cls
  have e : F = fun g => ∑' x : ↑(cls ⁻¹' {g}), c x := funext fun g => ((hF g).tsum_eq).symm
  have h4 : HasSum F (∑ x, c x) := by
    rw [e]
    exact h2
  rw [hs.unique h4]
  exact h1
end Formalism.L2.SG.LsDatumB
