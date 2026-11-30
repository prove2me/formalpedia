-- Prove2me | Theorems.hex_11.hex_3b.Thm_GlobalTheory_CharDepth_ValExt_exists_local_extension
-- name    : GlobalTheory.CharDepth.ValExt.exists_local_extension
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:27.200539+00:00
-- url     : https://prove2.me/theorems/113b66f6-ec8e-55d6-a4a5-ca165f6ea768
-- title:
--   Val Ext: exists local extension
-- statement:
--   The Val Ext construction uses the exists local extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLocalHomValuationExtension.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLocalHomValuationExtension.lean#L27-L36

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_d7.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsLocalHomExtension
import Definitions.hex_19.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLocalHomValuationExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.CharDepth
open IsLocalRing Formalism.L2.Pj

theorem GlobalTheory.CharDepth.ValExt.exists_local_extension :
    ∀ (T T' : CDVR) (φ : T.V →+* T'.V), Function.Injective φ → φ.Finite → ∀ (p : ℕ) [Fact p.Prime]
      (X : ValExt T p), ∃ ι' : T'.V →+* X.O, IsLocalHom ι' ∧ ι'.comp φ = X.ι := by sorry
