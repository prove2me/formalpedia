-- Prove2me | Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_mul
-- name    : Formalism.MainNotions.ColumnSystems.Pf.IsFac.mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:29:13.739309+00:00
-- url     : https://prove2.me/theorems/00c784db-16ba-5342-ad77-61f271e90239
-- title:
--   Is Fac: mul
-- statement:
--   The Is Fac construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/RestRawTail1Of.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/RestRawTail1Of.lean#L83-L106

import Definitions.hex_e7.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PairedLiftAtOfIdentity
import Definitions.hex_d7.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_HookKeyOrderGeOne
import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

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

theorem Formalism.MainNotions.ColumnSystems.Pf.IsFac.mul {w : O} {f f' sg sg' : RHH O X} {o o' : ℕ} (h : IsFac w f o sg) (h' : IsFac w f' o' sg') :
    IsFac w (f * f') (o + o') (sg * sg') := by sorry
