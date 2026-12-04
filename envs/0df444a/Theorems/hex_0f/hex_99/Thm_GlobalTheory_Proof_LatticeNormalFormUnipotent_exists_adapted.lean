-- Prove2me | Theorems.hex_0f.hex_99.Thm_GlobalTheory_Proof_LatticeNormalFormUnipotent_exists_adapted
-- name    : GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_adapted
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:41.980964+00:00
-- url     : https://prove2.me/theorems/0f99df56-2c7e-5953-a918-4e66f836a89f
-- title:
--   Lattice Normal Form Unipotent: exists adapted
-- statement:
--   The Lattice Normal Form Unipotent construction uses the exists adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L152-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeNormalFormUnipotent.lean#L152-L214

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y] {c : ℕ}

theorem GlobalTheory.Proof.LatticeNormalFormUnipotent.exists_adapted {q : O} (hq : Irreducible q) {X : Submodule F Y} {a : Fin c → Y}
    (p : Y →ₗ[F] X) (φ : Fin c → Y →ₗ[F] F) (ha : ∀ i j, φ i (a j) = if j = i then 1 else 0)
    (hy : ∀ y, y = p y + ∑ i, φ i y • a i) (Λ : Submodule O Y) [hΛ : Submodule.IsLattice F Λ] :
    ∃ (e : Fin c → ℤ) (u : Fin c → Y), (∀ i, φ i (u i) = 1) ∧ (∀ i j, i < j → φ j (u i) = 0) ∧
      Λ = Λ ⊓ X.restrictScalars O ⊔ ⨆ i, Submodule.span O {(algebraMap O F q) ^ (e i) • u i} := by sorry
