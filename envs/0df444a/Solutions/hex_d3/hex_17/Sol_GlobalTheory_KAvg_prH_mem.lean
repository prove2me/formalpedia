-- Prove2me | solution 1 for GlobalTheory.KAvg.prH_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:58:20.957569+00:00
-- url     : https://prove2.me/submissions/d66e8763-0526-42e1-99a4-b61a8f4a691d

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleTop
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryFiniteInfiniteSplit
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariant
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegral
import Theorems.hex_f3.hex_f1.Thm_GlobalTheory_ArchFinSplit_pr_sub_one
import Theorems.hex_2d.hex_28.Thm_GlobalTheory_ThK_at_partInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KAvg
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.ArchFinSplit
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable {X : Spc F E n}
namespace GlobalTheory.KAvg
theorem _root_.solution (g : UA σ X.J) : prH σ X.J (idem_realAd F) g ∈ UAt σ X (evI F) := by
  show At (evI F) (pr (realAd F 1) (mat g) - 1)
  rw [pr_sub_one]
  exact at_partInf (mat g - 1)
end GlobalTheory.KAvg
