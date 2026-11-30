-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.bad_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:27.359671+00:00
-- url     : https://prove2.me/submissions/14f5adef-e99e-4a8a-9f37-b59918186bd9

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_eb.hex_aa.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_add_ge_min


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {p : ℕ} {D : ℝ} {x y : KK O} (hx : ¬ vLE p x D) (hy : ¬ vLE p y D) : ¬ vLE p (x + y) D := by
  rintro ⟨q, hq, hqD⟩
  have h := valuation_add_ge_min p x y
  rw [hq] at h
  rcases min_le_iff.1 h with h1 | h1
  · obtain ⟨q', hq', hle⟩ := WithTop.le_coe_iff.1 h1
    exact hx ⟨q', hq', le_trans (by exact_mod_cast hle) hqD⟩
  · obtain ⟨q', hq', hle⟩ := WithTop.le_coe_iff.1 h1
    exact hy ⟨q', hq', le_trans (by exact_mod_cast hle) hqD⟩
end Formalism.MainNotions.ColumnSystems.Pf
