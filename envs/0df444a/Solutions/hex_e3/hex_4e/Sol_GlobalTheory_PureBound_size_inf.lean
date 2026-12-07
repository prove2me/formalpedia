-- Prove2me | solution 1 for GlobalTheory.PureBound.size_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:17:33.787924+00:00
-- url     : https://prove2.me/submissions/106fdaee-6d5b-4411-876b-9189012af647

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_77.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleIdentityStatement
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleSecondStatement
import Definitions.hex_6c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleThirdStatement
import Definitions.hex_87.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzLocalEval
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PureBound
namespace GlobalTheory.PureBound
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (x : AE F E) :
    GlobalTheory.IdeleDecay.size F E ((pairA F 1 0 : AF F) • x) = GlobalTheory.IdeleDecay.size F E x := by
  unfold GlobalTheory.IdeleDecay.size GlobalTheory.IdeleDecay.coord
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ z : AF F, (pairA F 1 0 * z).1 = z.1 := fun z => one_mul z.1
  unfold evI
  rw [h1]
end GlobalTheory.PureBound
