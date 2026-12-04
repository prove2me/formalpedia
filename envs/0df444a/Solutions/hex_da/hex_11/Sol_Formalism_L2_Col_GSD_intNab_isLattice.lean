-- Prove2me | solution 1 for Formalism.L2.Col.GSD.intNab_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:06.578359+00:00
-- url     : https://prove2.me/submissions/fb613218-c82d-45a2-9de4-509d005a4a4b

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_96.hex_6d.Thm_Formalism_L2_Col_GSD_isLattice_of_map
import Theorems.hex_43.hex_95.Thm_Formalism_DivisionValues_ValuationLatticeField_valLatF_isLattice
import Theorems.hex_32.hex_fb.Thm_Formalism_L2_Col_GSD_map_intNab
import Theorems.hex_ec.hex_74.Thm_Formalism_L2_DIV_CSD_I_injective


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
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}
variable (S)
namespace Formalism.L2.Col.GSD
theorem _root_.solution (h : S.Ok) (hD : ∀ d, Submodule.IsLattice K (S.Nab d)) :
    Submodule.IsLattice K S.intNab := by
  apply S.isLattice_of_map h
  rw [show S.intNab.map ((S.hCoord h).toLinearMap.restrictScalars (𝓞 K)) = (S.toCSD h).nabLat from
    S.map_intNab h S.outSec]
  let _ : Fintype S.Cl := h.fintypeCl
  exact ValuationLatticeField.valLatF_isLattice _ (S.toCSD h).I_injective _ fun c => hD _
end Formalism.L2.Col.GSD
