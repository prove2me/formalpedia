-- Prove2me | solution 1 for PIW.MassDataColumns.nMat_col_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:49:25.974111+00:00
-- url     : https://prove2.me/submissions/68554c96-d3da-4d70-a914-bde987481215

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
import Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}
namespace PIW.MassDataColumns
theorem _root_.solution (o : Idx r k → Fin k → K) (l : Idx r k → K) (g : K) (s : Idx r k) (hs : ¬ IsW s) :
    nMat o l g *ᵥ Pi.single s 1 = 0 := by
  ext t
  rw [Matrix.mulVec_single_one]
  rcases s with a | ((i | u) | b)
  · rfl
  · exact absurd ⟨i, rfl⟩ hs
  · rfl
  · rfl
end PIW.MassDataColumns
