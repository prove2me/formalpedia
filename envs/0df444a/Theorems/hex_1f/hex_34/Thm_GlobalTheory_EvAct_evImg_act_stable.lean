-- Prove2me | Theorems.hex_1f.hex_34.Thm_GlobalTheory_EvAct_evImg_act_stable
-- name    : GlobalTheory.EvAct.evImg_act_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T12:59:16.19122+00:00
-- url     : https://prove2.me/theorems/1f342d73-64d8-4493-aa84-87a70b9b94f4
-- title:
--   Ev Act: ev Img act stable
-- statement:
--   The Ev Act construction uses the ev Img act stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ValNatCastSmul.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ValNatCastSmul.lean#L89-L100

import Mathlib
import Definitions.hex_e8.hex_64.Def_ReciprocityTheory_DualLattices_EvActStatement
import Definitions.hex_e5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValNatCastSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct IsLocalRing Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2
open GlobalTheory GlobalTheory.EvAct
variable {R₀ : Type} [CommRing R₀]
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {B : BX R₀} {Tw : ATowerL R₀ p} {Dt : DualTower Tw}
  [Algebra ℤ_[p] (Tw.O : Type)] {Oe : Type} [CommRing Oe] [Algebra ℤ_[p] Oe] {σ : Oe ≃ₐ[ℤ_[p]] Oe}
  {cp : (Tw.O : Type)}

theorem GlobalTheory.EvAct.evImg_act_stable :
  (∀ {R₀ : Type} [CommRing R₀] {p : ℕ} [Fact p.Prime] {g : ℕ} {B : BX R₀} {Tw : ATowerL R₀ p} {Dt : DualTower Tw} [Algebra ℤ_[p] (Tw.O : Type)] {Oe : Type} [CommRing Oe] [Algebra ℤ_[p] Oe] {σ : Oe ≃ₐ[ℤ_[p]] Oe} {cp : (Tw.O : Type)} (D : Dat p g B Tw Dt Oe σ cp), EvActStatement D) := by sorry
