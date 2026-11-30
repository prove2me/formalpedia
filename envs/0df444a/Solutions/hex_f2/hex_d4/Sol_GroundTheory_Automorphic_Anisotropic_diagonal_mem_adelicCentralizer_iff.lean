-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.diagonal_mem_adelicCentralizer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:57.327973+00:00
-- url     : https://prove2.me/submissions/c7680e30-1061-4317-a06a-eb2701459f5e

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ} {m : Type*}
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution {L : m → Matrix (Fin n) (Fin n) K}
    {γ : GL (Fin n) K} :
    AdelicGLn.diagonal K n γ ∈ adelicCentralizer L ↔
      ∀ k, (γ : Matrix (Fin n) (Fin n) K) * L k = L k * γ := by
  have hinj : Function.Injective fun M : Matrix (Fin n) (Fin n) K => M.map (algebraMap K 𝔸[K]) :=
    Matrix.map_injective (AdeleRing.algebraMap_injective (𝓞 K) K)
  refine forall_congr' fun k => ?_
  show (γ : Matrix (Fin n) (Fin n) K).map (algebraMap K 𝔸[K]) * (L k).map (algebraMap K 𝔸[K]) =
      (L k).map (algebraMap K 𝔸[K]) * (γ : Matrix (Fin n) (Fin n) K).map (algebraMap K 𝔸[K]) ↔ _
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  exact hinj.eq_iff
end GroundTheory.Automorphic.Anisotropic
