-- Prove2me | Theorems.hex_27.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_dominant_of_isHighestWeightVector_polynomial
-- name    : Formalism.MainNotions.G.ColumnFamilies.dominant_of_isHighestWeightVector_polynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:33:55.365913+00:00
-- url     : https://prove2.me/theorems/279869b7-d988-5625-973b-406124f0a15b
-- title:
--   Column Families: dominant of is Highest Weight Vector polynomial
-- statement:
--   The Column Families construction uses the dominant of is Highest Weight Vector polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L228-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L228-L239

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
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
variable {F : Type} [Field F] [CharZero F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)

theorem Formalism.MainNotions.G.ColumnFamilies.dominant_of_isHighestWeightVector_polynomial (D : Formalism.BasicNotions.D7) (he : Function.Injective e) (a : Fin m → ℤ)
    (v : MvPolynomial (Fin N × Fin k) F) (hv : IsHWV (glOpsE F LL S e) a v) : Dominant a := by sorry
