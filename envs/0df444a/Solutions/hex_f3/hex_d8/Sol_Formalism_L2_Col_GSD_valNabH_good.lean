-- Prove2me | solution 1 for Formalism.L2.Col.GSD.valNabH_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:15:51.877973+00:00
-- url     : https://prove2.me/submissions/9fe6926c-7ab0-42d2-82bd-a6ddaed6cdda

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_fa.hex_65.Thm_Formalism_L2_Col_formH_good
import Theorems.hex_ab.hex_1a.Thm_P2M_Formalism_L2_Col_GSD_Rat_pos__eddd721971c0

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution (R : S.Rat) (d : S.D) (hD : Submodule.IsLattice K (S.Nab d)) : (S.valNabH d).Good :=
  formH_good S.bV S.pair R.pos' hD
end GSD
end Formalism.L2.Col
