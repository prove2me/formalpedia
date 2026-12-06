-- Prove2me | solution 1 for GlobalTheory.ThK.FixIsoAct.sq_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:16.081476+00:00
-- url     : https://prove2.me/submissions/2fede122-ed6a-41b7-9e9a-22908598c6ff

import Mathlib
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_27.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneEisensteinConstantTerm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open Matrix
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FixIsoAct
variable {A : Type} [CommRing A] (c : A →+* A)
namespace GlobalTheory.ThK.FixIsoAct
theorem _root_.solution {n m k : ℕ} (J : Matrix (Fin n) (Fin n) A) (M : Matrix (Fin n) (Fin m) A)
    (N : Matrix (Fin n) (Fin k) A) (p : Fin m → A) (q : Fin k → A) :
    sq c J (M *ᵥ p) (N *ᵥ q) = p ⬝ᵥ (Mᵀ * J * N.map c) *ᵥ fun i => c (q i) := by
  have e : (fun i => c ((N *ᵥ q) i)) = N.map c *ᵥ fun i => c (q i) := by
    funext i; exact RingHom.map_mulVec c N q i
  rw [sq, e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec p Mᵀ, Matrix.vecMul_transpose]
end GlobalTheory.ThK.FixIsoAct
