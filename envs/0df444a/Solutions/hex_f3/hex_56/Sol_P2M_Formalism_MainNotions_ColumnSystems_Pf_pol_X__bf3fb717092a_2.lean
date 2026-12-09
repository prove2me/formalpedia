-- Prove2me | solution 2 for P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_X__bf3fb717092a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:37:53.685477+00:00
-- url     : https://prove2.me/submissions/ef44cddf-97a6-4361-b87f-b1960183cc8d

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
import Theorems.hex_27.hex_0e.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_multideg_single__6c4dc673ce18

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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [DecidableEq ι] [Nontrivial K] (a : ι) (c : Fin n) :
    (X (a, c) : MvPolynomial (ι × Fin n) K) ∈ Pol K n (fun i => if i = a then 1 else 0) := by
  rw [Pol, MvPolynomial.mem_restrictSupport_iff, MvPolynomial.support_X]
  intro m hm
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hm
  subst hm
  intro i
  exact multideg_single' a c 1 i
end Formalism.MainNotions.ColumnSystems.Pf
