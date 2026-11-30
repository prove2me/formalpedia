-- Prove2me | Theorems.hex_2a.hex_d2.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_etale_section_boundary_of_mem_addSubgroup_closure
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.etale_section_boundary_of_mem_addSubgroup_closure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:44.669639+00:00
-- url     : https://prove2.me/theorems/2ad25382-ce46-5e8b-9ed2-8a7e561b20a6
-- title:
--   Flq: etale section boundary of mem add Subgroup closure
-- statement:
--   The Flq construction uses the etale section boundary of mem add Subgroup closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBdAddPf.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBdAddPf.lean#L8-L27

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_fa.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdAddPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq

theorem LateralTheory.CohomologicalPurity.Cl.Flq.etale_section_boundary_of_mem_addSubgroup_closure {R : Type} [CommRing R] (K : Cx R) {Y : Scheme.{0}} (U' : Y.Opens) (n : ℤ)
    (a : Sec (K.X n) Y) (ha : a ∈ AddSubgroup.closure {a | Bd K U' n a}) : Bd K U' n a := by sorry
