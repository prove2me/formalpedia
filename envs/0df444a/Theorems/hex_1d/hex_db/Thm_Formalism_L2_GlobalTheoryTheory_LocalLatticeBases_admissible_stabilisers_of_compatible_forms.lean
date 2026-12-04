-- Prove2me | Theorems.hex_1d.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_admissible_stabilisers_of_compatible_forms
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.admissible_stabilisers_of_compatible_forms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:24.992519+00:00
-- url     : https://prove2.me/theorems/1ddbe4a4-fe8d-5cde-a3a3-d3fe4ba30533
-- title:
--   Local Lattice Bases: admissible stabilisers of compatible forms
-- statement:
--   The Local Lattice Bases construction uses the admissible stabilisers of compatible forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleStabilisersOfCompatibleForms.lean#L189-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdmissibleStabilisersOfCompatibleForms.lean#L189-L196

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_85.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleStabilisersOfCompatibleForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.admissible_stabilisers_of_compatible_forms (Tf : FormsTied D u) : Formalism.MainNotions.product_first_zeroth_parts.admS D u := by sorry
