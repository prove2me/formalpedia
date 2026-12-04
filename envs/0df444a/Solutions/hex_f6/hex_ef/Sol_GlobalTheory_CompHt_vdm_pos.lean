-- Prove2me | solution 1 for GlobalTheory.CompHt.vdm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:21:35.841927+00:00
-- url     : https://prove2.me/submissions/9f99f0ba-d301-42fa-b82c-482c559fc13a

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.CompHt
theorem _root_.solution {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {la : ι → Fin N → R}
    (h : ∀ τ, StrictAnti (la τ)) : 0 < vdm la :=
  Finset.prod_pos fun τ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hl =>
    sub_pos.2 (h τ (Finset.mem_Ioi.1 hl))
end GlobalTheory.CompHt
