-- Prove2me | Theorems.hex_0f.hex_27.Thm_Formalism_L2_Col_qth_mulVec
-- name    : Formalism.L2.Col.qth_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:45:36.460478+00:00
-- url     : https://prove2.me/theorems/0f27f320-a59b-56f1-a6e9-ffefd5711257
-- title:
--   Col: qth mul Vec
-- statement:
--   The Col construction uses the qth mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthCloseScl.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthCloseScl.lean#L19-L22

import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Definitions.hex_39.hex_19.Def_Formalism_LocalToGlobal_Columns_QthCloseScl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : (q : E) ≠ 0)

theorem Formalism.L2.Col.qth_mulVec {m : ℕ} (W : Sp E m ≃ₗ[E] Sp E m) (x : Sp E m) :
    W x = x + (((toGLm E m W : GL (Fin m) E) : Matrix (Fin m) (Fin m) E) - 1).mulVec x := by sorry
