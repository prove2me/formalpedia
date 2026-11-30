-- Prove2me | Theorems.hex_30.hex_29.Thm_Formalism_IndefR_NX_finiteDimensional_Fm
-- name    : Formalism.IndefR.NX.finiteDimensional_Fm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:30:15.390752+00:00
-- url     : https://prove2.me/theorems/302904e6-3360-4073-baad-7ad718006b85
-- title:
--   NX: finite Dimensional Fm
-- statement:
--   The NX construction uses the finite Dimensional Fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/Objects.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/Objects.lean#L84-L87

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
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂}
attribute [instance] RatDat.fKs RatDat.nfKs RatDat.algKs RatDat.acgWL RatDat.modWL RatDat.modKsWL RatDat.towWL
  RatDat.modOLLWL RatDat.towOLLWL RatDat.modOKsWL RatDat.towOKsWL RatDat.nW RatDat.ipW RatDat.grpG
variable {tw : NTw R H what₂ LL0 N} (S : RatDat tw)

theorem Formalism.IndefR.NX.finiteDimensional_Fm (i : tw.Tw) (j : ℕ) (b : Bool) [FiniteDimensional S.Ks (FmK S j)] :
    FiniteDimensional (FractionRing (tw.O i)) (Fm S i j b) := by sorry
