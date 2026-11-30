-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.ramifiedLattice_of_chain_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:24.591783+00:00
-- url     : https://prove2.me/submissions/c209bfa9-2469-40c9-a9b7-d1afdb98612e

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_9a.hex_67.Thm_Formalism_MainNotions_product_first_zeroth_parts_column_exponent_lattice_bound
import Theorems.hex_11.hex_ad.Thm_Formalism_MainNotions_product_first_zeroth_parts_ramified_length_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) (hS : HidaSetting D u) (hKF : KFi D u) (hB : LemB D u) (h1 : Conclusion1 D u)
    (h3 : PointsLemma D u C) (h4 : LevelChainUOperatorCommutation D u) : Conclusion5 D u C := fun w hw =>
  ⟨(ramified_length_bound hS hB h1 w hw).1, column_exponent_lattice_bound C hC hS h1.1 hKF h3 h4 w hw, (ramified_length_bound hS hB h1 w hw).2⟩
end Formalism.MainNotions.product_first_zeroth_parts
