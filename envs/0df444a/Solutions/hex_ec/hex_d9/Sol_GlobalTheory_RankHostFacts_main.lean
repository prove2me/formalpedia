-- Prove2me | solution 1 for GlobalTheory.RankHostFacts.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:04.172893+00:00
-- url     : https://prove2.me/submissions/090cd58b-3ab1-442e-ad08-60ecf68782d6

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_69.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeHermitianRankAndHostDegreeEq
import Theorems.hex_a9.hex_ac.Thm_GlobalTheory_RankHostFacts_two_le_r_and_fdeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
open GlobalTheory GlobalTheory.RankHostFacts
namespace GlobalTheory.RankHostFacts
theorem _root_.solution : ∀ D : D7, 2 ≤ D.R.r ∧ ReciprocityTheory.ChartRestriction.G.FD.fdeg D.host.E = D.R.f :=
  two_le_r_and_fdeg
end GlobalTheory.RankHostFacts
