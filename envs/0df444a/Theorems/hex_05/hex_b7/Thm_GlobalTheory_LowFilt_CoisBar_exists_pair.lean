-- Prove2me | Theorems.hex_05.hex_b7.Thm_GlobalTheory_LowFilt_CoisBar_exists_pair
-- name    : GlobalTheory.LowFilt.CoisBar.exists_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:43:22.587667+00:00
-- url     : https://prove2.me/theorems/05b7f382-e4a7-5a57-a967-a54919dad398
-- title:
--   Cois Bar: exists pair
-- statement:
--   The Cois Bar construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicImageNotOntoModConjIdeal.lean#L29-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicImageNotOntoModConjIdeal.lean#L29-L58

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
import Definitions.hex_41.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModuliOfSignatureEq
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicImageNotOntoModConjIdeal
import Theorems.hex_95.hex_5a.Thm_GlobalTheory_Ex_TorsMatch_exists_pair
import Theorems.hex_ab.hex_08.Thm_GlobalTheory_LevCover_exists_pair
import Theorems.hex_67.hex_a5.Thm_GlobalTheory_MultiplierNorm_exists_pair
import Theorems.hex_3a.hex_25.Thm_GlobalTheory_TorsionCharacterExt_exists_pair
import Theorems.hex_52.hex_d1.Thm_GlobalTheory_ZM_GraphMor_exists_pair
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt GlobalTheory.LowFilt.CoisBar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.CoisBar.exists_pair (D : Datum H) {p : ℕ} (hp : p.Prime) (S : AddSubgroup D.La) (hpS : ∀ x : D.La, p • x ∈ S)
    {c : D.La} (hc : c ∉ S) : ∃ a : D.La, (∀ b ∈ S, (p : ℤ) ∣ D.EF a b) ∧ ¬ (p : ℤ) ∣ D.EF a c := by sorry
