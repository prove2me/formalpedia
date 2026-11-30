-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kerSmithAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:55.464295+00:00
-- url     : https://prove2.me/submissions/f474ad71-90f5-40dc-88c8-231c1006e122

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_b7.hex_b8.Thm_Formalism_MainNotions_ColumnSystems_Pf_ker_core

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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ}
    (h : BilinAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) : KerSmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS hH hC j Dj L₁ hD hG n al be β hSm a ha h0
  exact ker_core hS.2.1 _ _ L₁ al be hSm.2.2.2.1 hSm.2.2.2.2.1 hSm.2.2.2.2.2
    (h X W Qq O Kf ι σ jO w hS hH hC j n al be β hSm) hG a ha h0
end Formalism.MainNotions.ColumnSystems.Pf
