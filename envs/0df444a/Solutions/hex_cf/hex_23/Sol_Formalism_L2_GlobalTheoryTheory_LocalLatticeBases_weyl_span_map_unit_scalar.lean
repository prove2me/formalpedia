-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_span_map_unit_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:53:11.801435+00:00
-- url     : https://prove2.me/submissions/925052af-2da7-41ef-848c-c17e79b13597

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable (O : Subring ℂ) {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
variable {O}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (η : Oˣ) : (bwA_span O hn ν).map (mvPolynomialScalingMap O ((η : O) : ℂ)) = bwA_span O hn ν := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    show (η : O) • x ∈ bwA_span O hn ν
    exact (bwA_span O hn ν).smul_mem (η : O) hx
  · intro x hx
    refine ⟨((η⁻¹ : Oˣ) : O) • x, (bwA_span O hn ν).smul_mem _ hx, ?_⟩
    show (η : O) • (((η⁻¹ : Oˣ) : O) • x) = x
    rw [smul_smul, Units.mul_inv, one_smul]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
