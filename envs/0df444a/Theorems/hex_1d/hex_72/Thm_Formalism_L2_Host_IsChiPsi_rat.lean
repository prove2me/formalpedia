-- Prove2me | Theorems.hex_1d.hex_72.Thm_Formalism_L2_Host_IsChiPsi_rat
-- name    : Formalism.L2.Host.IsChiPsi.rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:35:21.694192+00:00
-- url     : https://prove2.me/theorems/1d725233-7d54-57bf-b92d-f80f5b0150a9
-- title:
--   Is Chi Psi: rat
-- statement:
--   The Is Chi Psi construction uses the rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L74-L89

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.L2.Host.IsChiPsi.rat {R : Ranks} {H : Formalism.BasicNotions.Host R} {χ : HChar H.E} (h : IsChiPsi H χ) (k : H.Eˣ) (z : H.E)
    (hz : z * H.conj (k : H.E) = k) : (((χ.inf k)⁻¹ : ℂˣ) : ℂ) = ∏ g : R.Psi, (H.emb (g : R.GG) z)⁻¹ := by sorry
