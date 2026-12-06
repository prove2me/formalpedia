-- Prove2me | solution 1 for GlobalTheory.EisRestrictDual.map_mulVec_mem_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:05:31.472656+00:00
-- url     : https://prove2.me/submissions/d7dd8e47-c09c-4c10-90e0-381fb2a36ad1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
import Theorems.hex_da.hex_91.Thm_GlobalTheory_EisRestrictDual_map_mulVec_tmul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.EisRestrictDual
theorem _root_.solution {a b : ℕ} (A : Matrix (Fin a) (Fin b) E) {L : Submodule (𝓞 E) (Fin b → E)}
    {L' : Submodule (𝓞 E) (Fin a → E)} (hA : ∀ z ∈ L, A *ᵥ z ∈ L') (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    {y : Fin b → Fv F v ⊗[F] E} (hy : y ∈ latLoc F L v) : A.map (inclR (Fv F v)) *ᵥ y ∈ latLoc F L' v := by
  refine latLoc_induction (p := fun y => A.map (inclR (Fv F v)) *ᵥ y ∈ latLoc F L' v)
    (fun c hc x hx => ?_) ?_ (fun y z hy hz => ?_) (fun y hy => ?_) hy
  · rw [map_mulVec_tmul]; exact tmul_mem_latLoc hc (hA x hx)
  · rw [Matrix.mulVec_zero]; exact zero_mem _
  · rw [Matrix.mulVec_add]; exact add_mem hy hz
  · rw [Matrix.mulVec_neg]; exact neg_mem hy
end GlobalTheory.EisRestrictDual
