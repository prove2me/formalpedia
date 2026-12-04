-- Prove2me | Theorems.hex_30.hex_21.Thm_Formalism_L2_Col_XiSign_prod
-- name    : Formalism.L2.Col.XiSign.prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:36:38.349393+00:00
-- url     : https://prove2.me/theorems/3021c722-8e48-5202-995c-f32f4fc78971
-- title:
--   Xi Sign: prod
-- statement:
--   The Xi Sign construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L171-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L171-L190

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks}
open Classical

theorem Formalism.L2.Col.XiSign.prod {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {ξ : Chr X.F X.E X.K}
    (h : XiSign Pr sel ξ) (ε : ℤˣ) :
    (∏ w : uSG Pr.vGs (QE sel ξ), if w.1 ∈ Pr.vGs then (1 : X.Kˣ) else resChar ξ w.1 (sgnU _ ε)) = 1 := by sorry
