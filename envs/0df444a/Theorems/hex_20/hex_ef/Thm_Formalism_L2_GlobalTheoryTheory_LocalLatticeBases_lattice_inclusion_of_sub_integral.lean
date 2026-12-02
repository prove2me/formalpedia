-- Prove2me | Theorems.hex_20.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_inclusion_of_sub_integral
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_of_sub_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:27:48.582286+00:00
-- url     : https://prove2.me/theorems/20ef29a6-019f-58db-8f64-d92fd6d6c66f
-- title:
--   Local Lattice Bases: lattice inclusion of sub integral
-- statement:
--   The Local Lattice Bases construction uses the lattice inclusion of sub integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfSubIntegral.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfSubIntegral.lean#L60-L66

import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_of_sub_integral
    (h1 : ∀ (D : D7) (u : D.what₂.Word) (Tt : FormsTied D u), BwLocBases D u Tt)
    (h2 : ∀ (D : D7) (u : D.what₂.Word) (Tt : FormsTied D u), BwSubInt D u Tt)
    (h3 : ∀ (D : D7) (u : D.what₂.Word) (Tt : FormsTied D u), BwLocGlob D u Tt) : WeightLatticeInclusionFamily := by sorry
