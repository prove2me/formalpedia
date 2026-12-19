-- Prove2me | Theorems.hex_0b.hex_e1.Thm_GlobalTheory_Ord2_VanishKato_tw_tw
-- name    : GlobalTheory.Ord2.VanishKato.tw_tw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:26:32.112489+00:00
-- url     : https://prove2.me/theorems/0be134b2-5ffa-5964-866e-42f5c42cd7d8
-- title:
--   Vanish Kato: tw tw
-- statement:
--   The Vanish Kato construction uses the tw tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VanishOrdOfKatoUse.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VanishOrdOfKatoUse.lean#L11-L15

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_f9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUse
import Theorems.hex_18.hex_30.Thm_Formalism_DivisionValues_Rb_tw_tw
import Theorems.hex_db.hex_27.Thm_GlobalTheory_CuspRep_CGu_tw_tw
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.VanishKato

theorem GlobalTheory.Ord2.VanishKato.tw_tw {Γ k : Type} [Group Γ] [Field k] {n : ℕ} (r : Γ →* GL (Fin n) k) (a b : Γ →* kˣ) :
    tw (tw r a) b = tw r (b * a) := by sorry
