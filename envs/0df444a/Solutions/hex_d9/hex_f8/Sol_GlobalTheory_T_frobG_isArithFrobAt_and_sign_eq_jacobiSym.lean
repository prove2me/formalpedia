-- Prove2me | solution 1 for GlobalTheory.T.frobG_isArithFrobAt_and_sign_eq_jacobiSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:04:43.895488+00:00
-- url     : https://prove2.me/submissions/17496887-6409-478c-a94e-cd773dfc3e5f

import Mathlib
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSign
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_2f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSignStatement
import Theorems.hex_29.hex_59.Thm_GlobalTheory_FrobSign_frobG_isArithFrob_and_sign


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (l : ℕ) [Fact l.Prime], l ∉ D.host.small → l ≠ D.host.q → l ≠ D.host.d → (∀ (Q : Ideal (𝓞 D.host.E)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(l : ℤ)})], IsArithFrobAt ℤ (D.host.sigmaOf (DV.frobG D l)) Q) ∧ ((((DV.frobG D l).1.2 : ℤˣ) : ℤ) = jacobiSym (-(D.host.d : ℤ)) l) := by
  first | exact @GlobalTheory.FrobSign.frobG_isArithFrob_and_sign | exact GlobalTheory.FrobSign.frobG_isArithFrob_and_sign | (intros; apply GlobalTheory.FrobSign.frobG_isArithFrob_and_sign <;> assumption)
end _root_.GlobalTheory.T
