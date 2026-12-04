-- Prove2me | Theorems.hex_0e.hex_9f.Thm_Formalism_L2_Col_CharT_WeilTied_unique
-- name    : Formalism.L2.Col.CharT.WeilTied.unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:21.625216+00:00
-- url     : https://prove2.me/theorems/0e9f8303-fc1a-5f65-a204-21ca965c338e
-- title:
--   Weil Tied: unique
-- statement:
--   The Weil Tied construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean#L97-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedC.lean#L97-L107

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.CharT.WeilTied.unique (hPr : Pr.Ok) {Ps Ps' : CharT X Pr} {σ₀ : X.K →+* ℂ} {xi0 : X.E}
    (h : Ps.WeilTied σ₀ xi0) (h' : Ps'.WeilTied σ₀ xi0) : Ps = Ps' := by sorry
