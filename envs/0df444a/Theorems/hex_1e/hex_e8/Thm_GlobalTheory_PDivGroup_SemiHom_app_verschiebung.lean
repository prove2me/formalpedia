-- Prove2me | Theorems.hex_1e.hex_e8.Thm_GlobalTheory_PDivGroup_SemiHom_app_verschiebung
-- name    : GlobalTheory.PDivGroup.SemiHom.app_verschiebung
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:24.118227+00:00
-- url     : https://prove2.me/theorems/1ee8d1d3-3c64-5081-a05c-98e41f083ff4
-- title:
--   Semi Hom: app verschiebung
-- statement:
--   The Semi Hom construction uses the app verschiebung property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L167-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L167-L176

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable {G}
variable (h' : (p : S) = 0) {σ : R →+* S} {G' : PDivGroup p S} (s : SemiHom σ G' G)

theorem GlobalTheory.PDivGroup.SemiHom.app_verschiebung (n : ℕ) (a : G.A n) :
    (s.frobTwist h h').app n ((verschiebung h G).app n a) =
      (verschiebung h' G').app n (s.app n a) := by sorry
