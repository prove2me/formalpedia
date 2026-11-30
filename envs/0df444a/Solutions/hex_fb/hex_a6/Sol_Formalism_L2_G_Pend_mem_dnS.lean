-- Prove2me | solution 1 for Formalism.L2.G.Pend.mem_dnS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:41:42.923867+00:00
-- url     : https://prove2.me/submissions/bb5052e6-ec79-43ed-8fad-22fc82b2ec10

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Theorems.hex_90.hex_85.Thm_Formalism_L2_G_Pend_upd_self
import Theorems.hex_18.hex_73.Thm_Formalism_L2_G_Pend_upd_ne
import Theorems.hex_bf.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_EE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
open Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P) (v : Fin P.nV) (i : ℕ)
namespace Formalism.L2.G.Pend
theorem _root_.solution (L L1 : P.Tup) : L ∈ dnS v i L1 ↔ Rel v i L L1 := by
  unfold dnS
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨?_, fun u hu => upd_ne v L1 A hu⟩
    rw [upd_self]
    exact (mem_EE P).1 hA
  · intro h
    refine ⟨L v, (mem_EE P).2 h.1, ?_⟩
    funext u
    by_cases hu : u = v
    · subst hu
      exact upd_self u L1 _
    · rw [upd_ne v L1 _ hu]
      exact (h.2 u hu).symm
end Formalism.L2.G.Pend
