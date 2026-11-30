-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.isotypicSumInitialLetters_multidegreeProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:08:02.530155+00:00
-- url     : https://prove2.me/submissions/4973a0eb-43e3-4cb4-b3ee-ab80c4ddcae9

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm
import Theorems.hex_1f.hex_52.Thm_Formalism_MainNotions_G_Joints_polProj_glAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable (D : Formalism.BasicNotions.D7) (F : Type) [Field F] [CharZero F] {N m : ℕ} (LL : Letters (Fin N)) (i : Fin (N + 1))
  (pi : Set (Fin m → ℤ))
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (b : Fin N → ℕ) (x : MvPolynomial (Fin N × Fin m) F) (hx : x ∈ isotypicSumInitialLetters F LL i pi) :
    polProj F b x ∈ isotypicSumInitialLetters F LL i pi := by
  have hle : isotypicSumInitialLetters F LL i pi ≤ Submodule.comap (polProj F b) (isotypicSumInitialLetters F LL i pi) := by
    refine iSup₂_le fun a ha x hx => ?_
    exact (le_iSup₂ (f := fun a (_ : a ∈ pi) => isoSub (glOps F m LL {l | l.val < i.val}) a) a ha)
      (isoSub_map_of_comm _ (polProj F b) (fun c d x => polProj_glAct b LL _ c d x) a x hx)
  exact hle hx
end Formalism.MainNotions.G.ColumnFamilies
