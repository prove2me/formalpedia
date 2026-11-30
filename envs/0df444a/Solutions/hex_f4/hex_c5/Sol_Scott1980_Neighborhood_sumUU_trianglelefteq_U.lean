-- Prove2me | solution 1 for Scott1980.Neighborhood.sumUU_trianglelefteq_U
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:39:09.617134+00:00
-- url     : https://prove2.me/submissions/4a633c80-38a0-47ef-93be-256ca08482cb

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem solution : sum U U U_mem_nonempty U_mem_nonempty ⊴ U := by
  have h := (theorem_8_8_b_strong sumUUPresentation).choose_spec.choose_spec
  exact ⟨Dprime iPlus jPlus, Dprime_subsystem iPlus jPlus, ⟨dprimeEquiv iPlus jPlus h.1 h.2.1⟩⟩
