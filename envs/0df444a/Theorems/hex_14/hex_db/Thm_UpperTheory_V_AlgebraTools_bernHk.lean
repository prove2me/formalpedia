-- Prove2me | Theorems.hex_14.hex_db.Thm_UpperTheory_V_AlgebraTools_bernHk
-- name    : UpperTheory.V.AlgebraTools.bernHk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:51:15.628367+00:00
-- url     : https://prove2.me/theorems/14db32c2-6b13-4833-b1ac-3a7dbd1c55bd
-- title:
--   Algebra Tools: bern Hk
-- statement:
--   The Algebra Tools construction uses the bern Hk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwBernHk.lean#L115-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwBernHk.lean#L115-L129

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_29.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwUnitHk
import Definitions.hex_45.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwThetaEx
import Definitions.hex_7a.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBernRel
import Definitions.hex_bc.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleQuad
import Definitions.hex_3c.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwPermMul
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_2f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkNorm
import Definitions.hex_a4.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBernHk
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.bernHk :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (A : Type) [CommRing A] (x : kˣ), IsUnif x → IsUnit (resCard k : A) → ∃ b : UpperTheory.V.AlgebraTools.Hk.Bern n (resCard k : A) (HkAlg A (iwC k n ⊤)), (∀ w, b.T w = hT A (iwC k n ⊤) (pm k n w)) ∧ ∀ i : Fin n, b.th (MvPolynomial.X i) * hT A (iwC k n ⊤) (pw x (fund n i)) = ((resCard k : A) ^ (i : ℕ)) • hT A (iwC k n ⊤) (pw x (fund n ((i : ℕ) + 1))) := by sorry
