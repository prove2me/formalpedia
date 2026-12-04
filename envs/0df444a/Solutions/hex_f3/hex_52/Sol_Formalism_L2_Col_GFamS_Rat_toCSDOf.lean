-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Rat.toCSDOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:08:11.600518+00:00
-- url     : https://prove2.me/submissions/0ccfe530-b3ad-4b5e-bca6-84ac496e8973

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
variable {F}
namespace Formalism.L2.Col.GFamS
namespace Rat
theorem _root_.solution (R : F.Rat) (h : F.Ok) (s : ∀ b, (F.mem b).Sec) : (F.toCSDOf h s).Rat where
  pair_rat := R.pair_rat
  act_rat := fun c γ i j => R.act_rat c.1 (γ : F.G c.1) i j
  pos := R.pos
end Rat
end Formalism.L2.Col.GFamS
