-- Prove2me | solution 1 for Freiman.section14_s0009_plan0001_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T22:21:48.930977+00:00
-- url     : https://prove2.me/submissions/482ebe04-5b9c-401d-b45a-c3fcd8065266

import Theorems.hex_37.hex_97.Thm_Freiman_section14_s0009_plan0001_metadata
import Theorems.hex_da.hex_0e.Thm_Freiman_section14_s0009_plan0001_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 9).plans.drop 1).take 1, section14PlanValid section14Catalog (section14State section14Catalog 9) p := by
  have hs : ((section14State section14Catalog 9).plans.drop 1).take 1 = [((section14State section14Catalog 9).plans[1]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0009_plan0001_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0009_plan0001_specs_all⟩

#print axioms solution
