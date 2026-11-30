-- Prove2me | solution 1 for Freiman.section14_s0015_plan0004_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-18T21:35:31.634825+00:00
-- url     : https://prove2.me/submissions/9d18c180-9a7b-4b93-847a-323edb8f7666

import Theorems.hex_16.hex_1f.Thm_Freiman_section14_s0015_plan0004_metadata
import Theorems.hex_99.hex_fa.Thm_Freiman_section14_s0015_plan0004_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 15).plans.drop 4).take 1, section14PlanValid section14Catalog (section14State section14Catalog 15) p := by
  have hs : ((section14State section14Catalog 15).plans.drop 4).take 1 = [((section14State section14Catalog 15).plans[4]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0015_plan0004_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0015_plan0004_specs_all⟩

#print axioms solution
