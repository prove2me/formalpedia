-- Prove2me | Theorems.hex_22.hex_ed.Thm_GlobalTheory_T_special_unitary_kottwitz_equivalence
-- name    : GlobalTheory.T.special_unitary_kottwitz_equivalence
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:32.713224+00:00
-- url     : https://prove2.me/theorems/22ed97db-a307-5d7c-8893-1da8574c8a08
-- title:
--   T: special unitary kottwitz equivalence
-- statement:
--   The T construction uses the special unitary kottwitz equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryKottwitzEquivalenceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryKottwitzEquivalenceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_39.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryKottwitzEquivalence
import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_93.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryKottwitzEquivalenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.special_unitary_kottwitz_equivalence : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (G : Matrix (Fin r) (Fin r) E) (L : Set (Fin r → E)) (s s' M : Matrix (Fin r) (Fin r) (GlobalTheory.AdLat.RA (maximalRealSubfield E) E)) (γ : Matrix (Fin r) (Fin r) E), GlobalTheory.SUVol.IsSA G s → GlobalTheory.SUVol.IsSA G s' → GlobalTheory.UCls.IsKM (IsCMField.complexConj E) G L 1 M → s' * M = GlobalTheory.UCls.ratM (maximalRealSubfield E) γ * s → γ.det = 1 → GlobalTheory.SUVol.SEquiv G L 1 s' s := by sorry
