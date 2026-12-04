-- Prove2me | solution 1 for Formalism.L2.Col.GSD.valH_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:59:07.959318+00:00
-- url     : https://prove2.me/submissions/55f6dee4-1aa2-4af1-b38d-011adb3cc044

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_f6.hex_2c.Thm_Formalism_L2_Col_formH_spec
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
theorem _root_.solution (R : S.Rat) (d : S.D) :
    FrameOK (S.valH d) ∧
    (∀ v (x y : S.V), Formalism.HermitianLatticesTheory.majAt (S.valH d).b (S.valH d).X v x y = S.pairAt v x y) ∧
    (∀ v (x : S.V), Formalism.HermitianLatticesTheory.normAt (S.valH d).b (S.valH d).X v x = Real.sqrt (S.pairAt v x x).re) :=
  formH_spec S.bV S.pair R.pos' (S.Del d)
end GSD
end Formalism.L2.Col
