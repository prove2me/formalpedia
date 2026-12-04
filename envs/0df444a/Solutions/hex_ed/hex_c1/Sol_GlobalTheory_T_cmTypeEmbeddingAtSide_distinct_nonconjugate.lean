-- Prove2me | solution 1 for GlobalTheory.T.cmTypeEmbeddingAtSide_distinct_nonconjugate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:27:38.582478+00:00
-- url     : https://prove2.me/submissions/d66b56db-a968-4f04-b988-00f8c9d96f9a

import Mathlib
import Definitions.hex_35.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeEmbeddingAtSideDistinctNonconjugate
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_4b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeEmbeddingAtSideDistinctNonconjugateStatement
import Theorems.hex_d2.hex_65.Thm_GlobalTheory_HeightCounting_FormsStep_kEmbT_cmDist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : TwR D.LL0 D.nd) (i : T.Tw) (b : Bool), GlobalTheory.AlgWtF.CMDist (kEmbT D T i b) := by
  first | exact @GlobalTheory.HeightCounting.FormsStep.kEmbT_cmDist | (intros; apply GlobalTheory.HeightCounting.FormsStep.kEmbT_cmDist <;> all_goals assumption)
