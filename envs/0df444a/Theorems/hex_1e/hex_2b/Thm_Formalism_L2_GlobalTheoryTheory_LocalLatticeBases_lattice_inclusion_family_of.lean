-- Prove2me | Theorems.hex_1e.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_inclusion_family_of
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_family_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:37.293476+00:00
-- url     : https://prove2.me/theorems/1e2b9a3c-3873-596b-9b30-cb8e8286c2b7
-- title:
--   Local Lattice Bases: lattice inclusion family of
-- statement:
--   The Local Lattice Bases construction uses the lattice inclusion family of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionFamilyOf.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionFamilyOf.lean#L36-L37

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_family_of (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → BwIncl D u) : WeightLatticeInclusionFamily := by sorry
