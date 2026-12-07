-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_PlaneEv_incM_one__0477468ef75c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:50.962624+00:00
-- url     : https://prove2.me/submissions/bf3650ac-ede0-4d4f-badc-2473c570041d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_63.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesExistStatement
import Definitions.hex_6f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesCompatibleStatement
import Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImageStatement
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicEvaluationPreservesSchwartzStatement
import Definitions.hex_f1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxEvaluationIdentityStatement
import Definitions.hex_8f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelSkewPlane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
namespace GlobalTheory.ThK.PlaneEv
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} :
    incM F (1 : Matrix (Fin n) (Fin n) E) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
end GlobalTheory.ThK.PlaneEv
