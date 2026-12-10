-- Prove2me | solution 1 for GlobalTheory.CuspFrom.flowMajSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:47:47.916363+00:00
-- url     : https://prove2.me/submissions/131cd0fb-4b07-4839-8b77-160e04c1a0cb

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_67.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicFlowMajorantCauchySchwarz
import Theorems.hex_66.hex_40.Thm_GlobalTheory_CuspFrom_FlowMaj_majForm_cs
import Theorems.hex_88.hex_73.Thm_GlobalTheory_CuspFrom_FlowMaj_herm_cs
import Theorems.hex_f8.hex_20.Thm_GlobalTheory_CuspFrom_FlowMaj_maj_flow
import Theorems.hex_58.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_maj_flow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CuspFrom
namespace GlobalTheory.CuspFrom
theorem _root_.solution : FlowMajSt := fun _ _ _ _ _ X =>
  ⟨fun _ hξ _ hx s hxs τ v hv => FlowMaj.maj_flow X hξ hx s hxs τ v hv,
    fun _ hx τ v w => ⟨FlowMaj.herm_cs X hx τ v w, FlowMaj.majForm_cs X hx τ v w⟩⟩
end GlobalTheory.CuspFrom
