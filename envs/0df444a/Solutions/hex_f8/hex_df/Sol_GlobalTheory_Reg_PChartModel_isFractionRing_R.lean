-- Prove2me | solution 1 for GlobalTheory.Reg.PChartModel.isFractionRing_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:20:41.80723+00:00
-- url     : https://prove2.me/submissions/1735d6b5-b6c5-4aa9-ab43-95b194064ddc

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_NotFamConstZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.PChartModel
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.Reg.PChartModel
theorem _root_.solution (P : PChart Xo c β) (e : P.Ω) : IsFractionRing (P.R e) P.Ω := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hz : z ∈ Subfield.closure (Set.range (algebraMap c.F P.Ω) ∪ (P.gens : Set P.Ω)) := by
    rw [P.frac]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have h : Subring.closure (Set.range (algebraMap c.F P.Ω) ∪ (P.gens : Set P.Ω)) ≤ (P.R e).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (⟨a, rfl⟩ | hy)
    · exact (P.R e).algebraMap_mem _
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hy)
  exact ⟨⟨a, h ha⟩, ⟨b, h hb⟩, rfl⟩
end GlobalTheory.Reg.PChartModel
