-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.fock_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:40:04.944943+00:00
-- url     : https://prove2.me/submissions/30169b99-f3e1-49d5-b3fe-66d7990dc5c5

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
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
theorem solution {σ : Type} (G : MvPolynomial σ (KK O)) : fock (0 : MvPolynomial σ (KK O)) G = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
