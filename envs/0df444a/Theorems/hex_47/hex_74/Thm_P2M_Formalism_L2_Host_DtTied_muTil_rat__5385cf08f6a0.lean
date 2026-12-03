-- Prove2me | Theorems.hex_47.hex_74.Thm_P2M_Formalism_L2_Host_DtTied_muTil_rat__5385cf08f6a0
-- name    : P2M_Formalism_L2_Host_DtTied_muTil_rat__5385cf08f6a0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:02.791201+00:00
-- url     : https://prove2.me/theorems/47743d6e-b9a2-56e9-ad55-ade98942a7a2
-- title:
--   P2 M Formalism L2 Host Dt Tied mu Til rat  5385cf08f6a0: P2 M Formalism L2 Host Dt Tied mu Til rat  5385cf08f6a0
-- statement:
--   The P2 M Formalism L2 Host Dt Tied mu Til rat  5385cf08f6a0 construction uses the P2 M Formalism L2 Host Dt Tied mu Til rat  5385cf08f6a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L110-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L110-L123

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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

theorem P2M_Formalism_L2_Host_DtTied_muTil_rat__5385cf08f6a0 {D : D7} {C : CharFrame D} (T : DtTied D C) (j : Fin D.R.m) (m : D.R.Psi → ℤ)
    (hm : ∀ g, (m g : ℚ) = eExp D j g) :
    letI := D.host.cmStar
    ∀ (k : D.host.Eˣ) (z : unitary D.host.E), (z : D.host.E) * D.host.conj (k : D.host.E) = k →
      ((D.muTil (j.1 + 1) (D.e1Dt z) : ℂˣ) : ℂ) = ∏ g : D.R.Psi, D.host.emb (g : D.R.GG) (z : D.host.E) ^ m g := by sorry

alias «Formalism».«L2».«Host».«DtTied».«muTil_rat'» := P2M_Formalism_L2_Host_DtTied_muTil_rat__5385cf08f6a0
