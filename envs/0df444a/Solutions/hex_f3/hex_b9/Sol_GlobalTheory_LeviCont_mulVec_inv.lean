-- Prove2me | solution 1 for GlobalTheory.LeviCont.mulVec_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:23:00.625702+00:00
-- url     : https://prove2.me/submissions/63c490be-8e0f-493c-a474-b7177c5246a5

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_db.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLevi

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
open GlobalTheory GlobalTheory.LeviCont
namespace GlobalTheory.LeviCont
theorem _root_.solution {A : Type} [CommRing A] {m : ℕ} (T T' : Matrix (Fin m) (Fin m) A) (hTT : T' * T = 1)
    (v : Fin m → A) (hv : T *ᵥ v = v) : T' *ᵥ v = v := by
  calc T' *ᵥ v = T' *ᵥ (T *ᵥ v) := by rw [hv]
    _ = v := by rw [Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec]
end GlobalTheory.LeviCont
