-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.unipotent_le_unipB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:38:19.299121+00:00
-- url     : https://prove2.me/submissions/c2aa2ece-7993-419e-90cd-0de685e9be55

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_80.hex_3e.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {n : ℕ} {u : GL (Fin n) K} (hu : u ∈ Iwasawa.unipotent K n) : u ∈ unipB K (Fin n) := by
  rw [Iwasawa.mem_unipotent] at hu
  exact (mem_unipB K).2 ⟨fun i j h => hu.1 h, hu.2⟩
end DiscreteGroups.sglob.DzRed
