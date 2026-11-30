-- Prove2me | Theorems.hex_46.hex_37.Thm_Formalism_L2_Host_DtTied_rat_val
-- name    : Formalism.L2.Host.DtTied.rat_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:26.905346+00:00
-- url     : https://prove2.me/theorems/4637fce4-2621-566d-ae6f-5abd21c1060f
-- title:
--   Dt Tied: rat val
-- statement:
--   The Dt Tied construction uses the rat val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L44-L56

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary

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

theorem Formalism.L2.Host.DtTied.rat_val {D : D7} {C : CharFrame D} (T : DtTied D C) (χ : HChar D.host.E) (f : D.Dt →* ℂˣ)
    (hf : ∀ a : Ideles D.host.E, IsFinIdele a → f (T.eDt a) = χ.1 a) :
    letI := D.host.cmStar
    ∀ (k : D.host.Eˣ) (z : unitary D.host.E), (z : D.host.E) * D.host.conj (k : D.host.E) = k →
      f (D.e1Dt z) = (χ.inf k)⁻¹ := by sorry
