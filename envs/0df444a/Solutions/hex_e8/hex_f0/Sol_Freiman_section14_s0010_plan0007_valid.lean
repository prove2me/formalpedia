-- Prove2me | solution 1 for Freiman.section14_s0010_plan0007_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T18:22:50.699848+00:00
-- url     : https://prove2.me/submissions/51d83baf-b072-4db2-aa12-804469f7496e

import Theorems.hex_47.hex_94.Thm_Freiman_section14_s0010_plan0007_metadata
import Theorems.hex_76.hex_d7.Thm_Freiman_section14_s0010_plan0007_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 10).plans.drop 7).take 1, section14PlanValid section14Catalog (section14State section14Catalog 10) p := by
  have hs : ((section14State section14Catalog 10).plans.drop 7).take 1 = [((section14State section14Catalog 10).plans[7]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0010_plan0007_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0010_plan0007_specs_all⟩

#print axioms solution
