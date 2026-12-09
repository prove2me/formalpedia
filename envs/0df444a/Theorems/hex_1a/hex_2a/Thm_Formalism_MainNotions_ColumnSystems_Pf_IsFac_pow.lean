-- Prove2me | Theorems.hex_1a.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_pow
-- name    : Formalism.MainNotions.ColumnSystems.Pf.IsFac.pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:41:55.669025+00:00
-- url     : https://prove2.me/theorems/1a2a804d-e321-5bcb-b5d7-3c35936e8cf4
-- title:
--   Is Fac: pow
-- statement:
--   The Is Fac construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L168-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L168-L175

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow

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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]

theorem Formalism.MainNotions.ColumnSystems.Pf.IsFac.pow {w : O} {f sg : RHH O X} {o : ℕ} (h : IsFac w f o sg) (u : ℕ) : IsFac w (f ^ u) (u * o) (sg ^ u) := by sorry
