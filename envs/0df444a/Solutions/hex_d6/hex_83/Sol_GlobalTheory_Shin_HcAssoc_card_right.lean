-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.card_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:10:04.332919+00:00
-- url     : https://prove2.me/submissions/f04aedbf-4b0a-4c54-ab8f-657ccc0b5a0b

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_39.hex_d4.Thm_GlobalTheory_Shin_HcAssoc_card_comap
import Theorems.hex_db.hex_b4.Thm_GlobalTheory_T_exists_blockParabolic_subgroup_levi_projection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution [Finite F] {a b c n : ℕ} (hn : n = a + b + c) :
    Nat.card {x : GL (Fin n) F // InPar a x ∧ InPar b (brG a (b + c) x)} * Nat.card (GL (Fin (b + c)) F) =
      Nat.card {p : GL (Fin (b + c)) F // InPar b p} * Nat.card {p : GL (Fin n) F // InPar a p} := by
  obtain ⟨H, π, hH, hsu, hπ, -, -⟩ := GlobalTheory.T.exists_blockParabolic_subgroup_levi_projection F a (b + c) n (by omega)
  obtain ⟨H', -, hH', -, -, -, -⟩ := GlobalTheory.T.exists_blockParabolic_subgroup_levi_projection F b c (b + c) rfl
  have k := card_comap π hsu ((⊤ : Subgroup (GL (Fin a) F)).prod H')
  have mem : ∀ p : H, p ∈ ((⊤ : Subgroup (GL (Fin a) F)).prod H').comap π ↔ InPar b (brG a (b + c) p.1) := by
    intro p
    rw [Subgroup.mem_comap, Subgroup.mem_prod, hπ]
    simp [hH']
  have e1 : Nat.card (((⊤ : Subgroup (GL (Fin a) F)).prod H').comap π) =
      Nat.card {x : GL (Fin n) F // InPar a x ∧ InPar b (brG a (b + c) x)} :=
    Nat.card_congr ⟨fun p => ⟨p.1.1, (hH _).1 p.1.2, (mem p.1).1 p.2⟩,
      fun x => ⟨⟨x.1, (hH _).2 x.2.1⟩, (mem _).2 x.2.2⟩, fun p => rfl, fun x => rfl⟩
  have e2 : Nat.card ((⊤ : Subgroup (GL (Fin a) F)).prod H') =
      Nat.card (GL (Fin a) F) * Nat.card {p : GL (Fin (b + c)) F // InPar b p} := by
    rw [Nat.card_congr (Subgroup.prodEquiv ⊤ H').toEquiv, Nat.card_prod, Subgroup.card_top,
      Nat.card_congr (Equiv.subtypeEquivRight hH')]
  have e3 : Nat.card H = Nat.card {p : GL (Fin n) F // InPar a p} :=
    Nat.card_congr (Equiv.subtypeEquivRight hH)
  rw [e1, e2, e3, Nat.card_prod] at k
  have ha : 0 < Nat.card (GL (Fin a) F) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [show Nat.card (GL (Fin a) F) * (Nat.card {x : GL (Fin n) F // InPar a x ∧ InPar b (brG a (b + c) x)} *
    Nat.card (GL (Fin (b + c)) F)) = Nat.card {x : GL (Fin n) F // InPar a x ∧ InPar b (brG a (b + c) x)} *
    (Nat.card (GL (Fin a) F) * Nat.card (GL (Fin (b + c)) F)) by ring, k]
  ring
end GlobalTheory.Shin.HcAssoc
