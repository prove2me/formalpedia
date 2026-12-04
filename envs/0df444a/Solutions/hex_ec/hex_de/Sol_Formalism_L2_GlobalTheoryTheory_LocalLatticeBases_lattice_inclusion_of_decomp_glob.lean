-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.lattice_inclusion_of_decomp_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:15:01.284821+00:00
-- url     : https://prove2.me/submissions/f546fb28-9c5a-4e3a-93b5-0c3a3b2d4dd6

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Theorems.hex_cd.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_subInt_of_block
import Theorems.hex_91.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_block_of_decomp
import Theorems.hex_20.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_lattice_inclusion_of_sub_integral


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
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution
    (h1 : ∀ (D : D7) (u : D.what₂.Word) (Tt : FormsTied D u), BwLocBases D u Tt)
    (h2 : ∀ (D : D7) (u : D.what₂.Word) (Tt : FormsTied D u), BwDecomp D u Tt)
    (h3 : ∀ (D : D7) (u : D.what₂.Word) (Tt : FormsTied D u), BwLocGlob D u Tt) : WeightLatticeInclusionFamily := lattice_inclusion_of_sub_integral h1 (fun D u Tt => bwA_subInt_of_block D u Tt (bwA_block_of_decomp D u Tt (h2 D u Tt))) h3
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
