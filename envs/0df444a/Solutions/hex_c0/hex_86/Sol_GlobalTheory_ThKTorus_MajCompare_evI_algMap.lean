-- Prove2me | solution 1 for GlobalTheory.ThKTorus.MajCompare.evI_algMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:34:53.25735+00:00
-- url     : https://prove2.me/submissions/d9a22fa6-9c80-4e4d-9a88-c1a8aed9d687

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockScaledNormDecay
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.MajCompare
namespace GlobalTheory.ThKTorus.MajCompare
theorem _root_.solution (F : Type) [Field F] [NumberField F] (x : F) :
    evI F (algebraMap F (AF F) x) = mixedEmbedding F x := by
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]; rfl
end GlobalTheory.ThKTorus.MajCompare
