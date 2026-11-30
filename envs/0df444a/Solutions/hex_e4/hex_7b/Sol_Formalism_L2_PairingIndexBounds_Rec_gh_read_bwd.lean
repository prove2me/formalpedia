-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.gh_read_bwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:43:50.057849+00:00
-- url     : https://prove2.me/submissions/80e7bbfa-eb46-41bc-bce5-245f6465f30d

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_06.hex_76.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_rsmul
import Theorems.hex_42.hex_0b.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_local_global
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (I : Ideal R) {γ B : R} (v : HeightOneSpectrum R) (hγ0 : γ ≠ 0) (hγI : γ ∈ I)
    (hcopB : ∀ s : R, s ∉ v.asIdeal → IsCoprime s B) (Y : Submodule R (Matrix m n K)) {w : Matrix m n K}
    (hB : B • w ∈ I • Y) {s : R} (hs : s ∉ v.asIdeal) (h : s • ((algebraMap R K γ)⁻¹ • w) ∈ Y) :
    w ∈ I • Y := by
  have hγ : algebraMap R K γ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hγ0
  refine gh_local_global _ (hcopB s hs) ?_ hB
  have : s • w = γ • (s • ((algebraMap R K γ)⁻¹ • w)) := by
    rw [gh_rsmul γ, smul_comm (algebraMap R K γ) s, smul_smul, mul_inv_cancel₀ hγ, one_smul]
  rw [this]; exact Submodule.smul_mem_smul hγI h
end Formalism.L2.PairingIndexBounds.Rec
