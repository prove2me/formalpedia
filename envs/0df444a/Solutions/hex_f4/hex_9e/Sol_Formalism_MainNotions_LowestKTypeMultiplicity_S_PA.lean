-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.S_PA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:46:59.065976+00:00
-- url     : https://prove2.me/submissions/12097473-8c08-471f-b6fe-16017f180729

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_99.hex_e6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_N_PA
import Theorems.hex_88.hex_b7.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_W_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {t : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ht : t ∈ Sset k r z) {a : ℕ} (ha : a ≤ r)
    {v : Fin (2 * r + k + 1) → ℂ} (hv : v ∈ PA k r a) : t *ᵥ v ∈ PA k r a := by
  obtain ⟨h, hh, m, hm, rfl⟩ := ht
  rw [← Matrix.mulVec_mulVec, W_fix hh ha (N_PA hm ha hv)]
  exact N_PA hm ha hv
end Formalism.MainNotions.LowestKTypeMultiplicity
