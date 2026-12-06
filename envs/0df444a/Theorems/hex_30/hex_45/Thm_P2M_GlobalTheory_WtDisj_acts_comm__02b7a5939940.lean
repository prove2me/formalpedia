-- Prove2me | Theorems.hex_30.hex_45.Thm_P2M_GlobalTheory_WtDisj_acts_comm__02b7a5939940
-- name    : P2M_GlobalTheory_WtDisj_acts_comm__02b7a5939940
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:02:06.61652+00:00
-- url     : https://prove2.me/theorems/30453468-d369-5c5b-8fcb-3e2318cc3093
-- title:
--   P2 M Global Theory Wt Disj acts comm  02b7a5939940: P2 M Global Theory Wt Disj acts comm  02b7a5939940
-- statement:
--   The P2 M Global Theory Wt Disj acts comm  02b7a5939940 construction uses the P2 M Global Theory Wt Disj acts comm  02b7a5939940 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaLiftVanishing.lean#L147-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaLiftVanishing.lean#L147-L159

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwar
import Definitions.hex_5c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionFockDegreeFormulaStatement
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMulOfAdaptedPlaneStatement
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaLiftVanishing
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.WtDisj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_WtDisj_acts_comm__02b7a5939940 {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (om : Rep σ Y W) {k k' : UA σ W.J} (hkk : k * k' = k' * k)
    {f f₁ f₂ g₁ g₂ : SInf F (Fin n × Fin d)} (h1 : Acts (evI F) (om (1, k')) (⇑f) (⇑f₁))
    (h2 : Acts (evI F) (om (1, k)) (⇑f₁) (⇑f₂)) (h3 : Acts (evI F) (om (1, k)) (⇑f) (⇑g₁))
    (h4 : Acts (evI F) (om (1, k')) (⇑g₁) (⇑g₂)) : f₂ = g₂ := by sorry

alias «GlobalTheory».«WtDisj».«acts_comm'» := P2M_GlobalTheory_WtDisj_acts_comm__02b7a5939940
