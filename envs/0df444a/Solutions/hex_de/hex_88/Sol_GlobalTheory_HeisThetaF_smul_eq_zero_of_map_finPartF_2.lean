-- Prove2me | solution 2 for GlobalTheory.HeisThetaF.smul_eq_zero_of_map_finPartF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:06:00.330411+00:00
-- url     : https://prove2.me/submissions/96c2f0ae-ed00-4102-a56b-79f4fbda0f9a

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Theorems.hex_fe.hex_07.Thm_GlobalTheory_HeisThetaF_smul_eq_zero_of_finPartF
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeisThetaF
theorem _root_.solution {nS nT : ℕ} {u : WOF F E nS nT} (hu : u.map (finPartF F E) = 0) :
    pairA F 0 1 • u = 0 := by
  ext i j
  exact smul_eq_zero_of_finPartF (congrFun (congrFun hu i) j)
end GlobalTheory.HeisThetaF
