-- Prove2me | Theorems.hex_47.hex_ff.Thm_GlobalTheory_MixedPlane_rankMat_mulVec
-- name    : GlobalTheory.MixedPlane.rankMat_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:57.654795+00:00
-- url     : https://prove2.me/theorems/47fffe41-72ef-51e0-834c-20347470f7d2
-- title:
--   Mixed Plane: rank Mat mul Vec
-- statement:
--   The Mixed Plane construction uses the rank Mat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L155-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L155-L161

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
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
open GlobalTheory GlobalTheory.MixedPlane
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}

theorem GlobalTheory.MixedPlane.rankMat_mulVec {N k : Type} [Fintype N] [DecidableEq N] [Fintype k] [DecidableEq k] (c : R →+* R)
    (D : Matrix N N R) (P : Matrix N k R) (C : Matrix k k R) (v : N → R) :
    rankMat c D P C *ᵥ v = v + P *ᵥ (C *ᵥ (fun j => v ⬝ᵥ D *ᵥ fun r => c (P r j))) := by sorry
