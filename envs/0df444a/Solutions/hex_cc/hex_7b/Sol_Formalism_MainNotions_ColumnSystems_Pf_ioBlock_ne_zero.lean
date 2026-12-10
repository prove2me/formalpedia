-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ioBlock_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:50:14.50427+00:00
-- url     : https://prove2.me/submissions/8c1f30d3-ea4a-4e65-8bcb-e6d1a11520a3

import Definitions.hex_0f.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestRoom
import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Definitions.hex_b0.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockMonomial
import Definitions.hex_eb.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFTrueDeg
import Definitions.hex_30.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoBlockNeZero
import Theorems.hex_ec.hex_f0.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioBlock_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hp : 0 < X.p) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m)
    {u : MvPolynomial (BV C0 CE1 CE2 X j) (KK O)} (hu : u ≠ 0) : ioBlock (KK O) X.p C0 CE1 CE2 X j b u ≠ 0 := by
  intro h
  apply hu
  ext μ
  rw [← ioBlock_coeff hp j b u μ, h, coeff_zero, coeff_zero]
end Formalism.MainNotions.ColumnSystems.Pf
