-- Prove2me | Theorems.hex_44.hex_47.Thm_GlobalTheory_T_finiteDimensional_localisation_space_all
-- name    : GlobalTheory.T.finiteDimensional_localisation_space_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:38:34.297482+00:00
-- url     : https://prove2.me/theorems/444706bd-7a06-5e1a-9e78-8847b9d65260
-- title:
--   T: finite Dimensional localisation space all
-- statement:
--   The T construction uses the finite Dimensional localisation space all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalLocalisationSpaceAllStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalLocalisationSpaceAllStatement.lean#L8-L9

import Mathlib
import Definitions.hex_72.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalLocalisationSpaceAll
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalLocalisationSpaceAllStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_localisation_space_all : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂), FinDimV B := by sorry
