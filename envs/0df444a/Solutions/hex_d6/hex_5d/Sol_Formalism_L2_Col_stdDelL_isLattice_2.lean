-- Prove2me | solution 2 for Formalism.L2.Col.stdDelL_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:45:57.209195+00:00
-- url     : https://prove2.me/submissions/0d82b7ee-7182-4f38-a614-66842bcacba9

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_98.hex_78.Thm_Formalism_L2_Col_stdDelL_eq
import Theorems.hex_86.hex_2a.Thm_Formalism_L2_Col_brz_colLat_one_lattice
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ} (lam : DomWeight n)
namespace Formalism.L2.Col
theorem _root_.solution : Submodule.IsLattice K (stdDelL K lam) := by
  rw [stdDelL_eq]
  exact (nabDelLattice K Unit n (oneW lam) _ fun _ => brz_colLat_one_lattice K).2
end Formalism.L2.Col
