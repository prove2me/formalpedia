-- Prove2me | Theorems.hex_27.hex_07.Thm_Formalism_IndefR_NX_IsThOf_unique
-- name    : Formalism.IndefR.NX.IsThOf.unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:36:43.216503+00:00
-- url     : https://prove2.me/theorems/2707c91d-27a4-5ed0-8390-e011e114d947
-- title:
--   Is Th Of: unique
-- statement:
--   The Is Th Of construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/Objects.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/Objects.lean#L171-L174

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_ca.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct Formalism.BasicNotions
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂} {tw : NTw R H what₂ LL0 N} (S : RatDat tw)

theorem Formalism.IndefR.NX.IsThOf.unique {j : ℕ} {σ0 : what₂.LL →+* ℂ} {thC : S.W j σ0} {x y : ↥LL0 ⊗[S.Ks] FmK S j}
    (hinj : Function.Injective fun z : ↥LL0 ⊗[S.Ks] FmK S j => (S.A j).j σ0 (inWL S j z))
    (hx : IsThOf S j σ0 thC x) (hy : IsThOf S j σ0 thC y) : x = y := by sorry
