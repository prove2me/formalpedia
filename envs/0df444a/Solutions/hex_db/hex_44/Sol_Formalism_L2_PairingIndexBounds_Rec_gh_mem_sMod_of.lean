-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.gh_mem_sMod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:40.966835+00:00
-- url     : https://prove2.me/submissions/95e4357d-94b1-49eb-8648-8dd165982aaf

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_06.hex_76.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_rsmul
import Theorems.hex_0c.hex_a5.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_mem_sMod_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {k : K} {Y : Submodule R (Matrix m n K)} {r c : R} {z : Matrix m n K}
    (hz : r • z ∈ Y) (hk : k * algebraMap R K r = algebraMap R K c) : c • z ∈ sMod k Y := by
  refine (gh_mem_sMod_iff k Y _).2 ⟨r • z, hz, ?_⟩
  rw [gh_rsmul r z, gh_rsmul c z, smul_smul, hk]
end Formalism.L2.PairingIndexBounds.Rec
