-- Prove2me | solution 1 for GlobalTheory.NLink.Adm4Tab.placesOver_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:15.960165+00:00
-- url     : https://prove2.me/submissions/3d7e211c-4e6b-4177-a5d7-deab9ae627e0

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_47.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherMore
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTableOfLocalBounds
import Theorems.hex_a2.hex_99.Thm_UpperTheory_Reformulated_B_Qk8_exists_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.Adm4Tab
namespace GlobalTheory.NLink.Adm4Tab
theorem _root_.solution (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p.Prime) :
    (placesOver E p).Nonempty :=
  by apply _root_.UpperTheory.Reformulated.B.Qk8.exists_place <;> assumption
end GlobalTheory.NLink.Adm4Tab
