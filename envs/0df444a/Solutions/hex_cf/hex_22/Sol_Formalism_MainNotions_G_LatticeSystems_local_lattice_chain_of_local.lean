-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.local_lattice_chain_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:50.452554+00:00
-- url     : https://prove2.me/submissions/66229879-ceec-4df7-8b40-5d2576a00229

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_c1.hex_c1.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_smul
import Theorems.hex_44.hex_4e.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_ch_cancel__ce8078b86b01

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (h : RestLocD G v) : LocalLatticeChain G v tv := by
  intro Lv hLv
  obtain ⟨ha, hb, hc1, hc2⟩ := h Lv hLv
  refine ⟨ha, hb, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx2 : x ∈ predual (Formalism.GradedWeylDivisibility.dualLat G.O G.Kf
      (HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv)) := by
    intro ψ hψ
    apply hx ψ
    refine ⟨?_, ?_⟩
    · refine ⟨G.P.w ^ tv • ψ, Submodule.smul_mem _ _ hψ, ?_⟩
      rw [ch_w_smul]
      exact ch_cancel' G v tv _
    · refine (Submodule.mem_iInf _).2 fun e => (Submodule.mem_iInf _).2 fun he => ?_
      exact hc1 e he.1 he.2 hψ
  exact hc2 hx2
end Formalism.MainNotions.G.LatticeSystems
