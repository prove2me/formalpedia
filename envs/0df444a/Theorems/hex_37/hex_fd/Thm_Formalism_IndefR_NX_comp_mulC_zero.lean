-- Prove2me | Theorems.hex_37.hex_fd.Thm_Formalism_IndefR_NX_comp_mulC_zero
-- name    : Formalism.IndefR.NX.comp_mulC_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:11:04.755045+00:00
-- url     : https://prove2.me/theorems/37fdf4fa-90e2-47d2-8315-ae7f2c5ac7d2
-- title:
--   NX: comp mul C zero
-- statement:
--   The NX construction uses the comp mul C zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L27-L31

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX

theorem Formalism.IndefR.NX.comp_mulC_zero {K : Type} [Field K] {q : ℕ} (θ : Multiplicative (ZMod q) →* Kˣ) :
    θ.comp (mulC (0 : ZMod q)) = 1 := by sorry
