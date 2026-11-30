-- Prove2me | Theorems.hex_47.hex_40.Thm_UpperTheory_Ram_QSq_notMem
-- name    : UpperTheory.Ram.QSq_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:24:02.16088+00:00
-- url     : https://prove2.me/theorems/474038e7-5b43-59f6-af06-89e371df3703
-- title:
--   Ram: QSq not Mem
-- statement:
--   The Ram construction uses the QSq not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/OffSmall.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/OffSmall.lean#L31-L33

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Formalism.BasicNotions
open scoped Pointwise
open UpperTheory UpperTheory.Ram
variable {R : Ranks} (H : Host R)

theorem UpperTheory.Ram.QSq_notMem {A : Type} [CommRing A] {Q : Ideal A} (hQ : Q ≠ ⊤) {l : ℕ} (hl : l.Prime) (hs : l ∉ H.small) (hq : l ≠ H.q)
    (hlQ : (l : A) ∈ Q) : ((H.QS * H.q : ℕ) : A) ∉ Q := by sorry
