-- Prove2me | Theorems.hex_1e.hex_9b.Thm_Formalism_L2_Col_GSplit_unitOf_res
-- name    : Formalism.L2.Col.GSplit.unitOf_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:37:41.180336+00:00
-- url     : https://prove2.me/theorems/1e9b0ed6-df30-5cef-bc93-9441ab3c9546
-- title:
--   GSplit: unit Of res
-- statement:
--   The GSplit construction uses the unit Of res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlPl.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlPl.lean#L174-L178

import Definitions.hex_d5.hex_75.Def_Formalism_LocalToGlobal_Columns_TiedGlCore
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM)
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok)
variable {hc}

theorem Formalism.L2.Col.GSplit.unitOf_res (S : GSplit (Pr := Pr) hc) (i : Fin 2) (v : HeightOneSpectrum (𝓞 X.F)) (h : (Pr.g i : 𝓞 X.F) ∈ v.asIdeal)
    (ϖ : 𝓞 X.E) (hϖ : (Pr.g i : 𝓞 X.E) ∣ ϖ - 1) :
    IsLocalRing.residue (v.adicCompletionIntegers X.F) (S.unitOf hPr i v h ϖ hϖ) = 1 := by sorry
