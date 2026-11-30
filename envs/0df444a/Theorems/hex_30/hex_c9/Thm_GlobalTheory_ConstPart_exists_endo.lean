-- Prove2me | Theorems.hex_30.hex_c9.Thm_GlobalTheory_ConstPart_exists_endo
-- name    : GlobalTheory.ConstPart.exists_endo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:06.909997+00:00
-- url     : https://prove2.me/theorems/30c967c9-0201-5066-b1b6-7f870f0a26fa
-- title:
--   Const Part: exists endo
-- statement:
--   The Const Part construction uses the exists endo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentConstPart.lean#L387-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentConstPart.lean#L387-L402

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraResiduePointIdempotentsOverOCStatement
import Definitions.hex_03.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupResidueFieldTateLevelSectionStatement
import Definitions.hex_17.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentConstPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstPart
open Classical
variable {O : Type} [CommRing O] [IsLocalRing O]
variable {p : ℕ} [Fact p.Prime] [IsDomain O] {G : PDivGroup p O}
  {s : G.TateOver (IsLocalRing.ResidueField O) →ₗ[ℤ_[p]] G.Tate}
  {hpt : ∀ (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O),
    ∃ t : G.TateOver (IsLocalRing.ResidueField O), t.pt n = c}
  (hs : ∀ t, G.tatePush (Algebra.ofId O (IsLocalRing.ResidueField O)) (s t) = t)
  (hw : ∀ (n : ℕ) (t t' : G.TateOver (IsLocalRing.ResidueField O)),
    t.pt n = t'.pt n → (s t).pt n = (s t').pt n)
  [∀ n, Fintype (G.A n →ₐ[O] IsLocalRing.ResidueField O)]
  {e : ∀ n, (G.A n →ₐ[O] IsLocalRing.ResidueField O) → G.A n} (he : ∀ n, IdemData (G.A n) (e n))
include hs hw hpt he

theorem GlobalTheory.ConstPart.exists_endo (H : HasIdem O) : ∃ u : G ⟶ G, u ≫ u = u ∧
    (∀ (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O) (a : G.A n), c (u.app n a) = c a) ∧
    ∀ n, ∃ N : ℕ, Nonempty ((u.app n : G.A n →ₐ[O] G.A n).range ≃ₐ[O] (Fin N → O)) := by sorry
