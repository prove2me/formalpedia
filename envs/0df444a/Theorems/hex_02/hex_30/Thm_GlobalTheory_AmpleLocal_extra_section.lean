-- Prove2me | Theorems.hex_02.hex_30.Thm_GlobalTheory_AmpleLocal_extra_section
-- name    : GlobalTheory.AmpleLocal.extra_section
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:19:50.021013+00:00
-- url     : https://prove2.me/theorems/0230a555-86f8-4f9d-92bc-f9b9dffe4cd4
-- title:
--   Ample Local: extra section
-- statement:
--   The Ample Local construction uses the extra section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L386-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L386-L502

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
variable {ι : Type} {U : ι → Z.Opens} {G : ι → Fn Z}
variable (hU : ∀ z, ∃ i, z ∈ U i) (hG : ∀ i z, IsUnit (G i z))
include hU hG

theorem GlobalTheory.AmpleLocal.extra_section {T : Type} [Finite T] {W₀ : Z.Opens} {N d : ℕ} {s : T → Fn Z} (hs : ∀ j, Sc U G W₀ N (s j))
    {D : T → Z.Opens} (hD : ∀ j, IsLoc (D j) W₀ (s j)) (cov : ∀ z ∈ W₀, ∃ j, z ∈ D j) (aff : ∀ j, IsAffineOpen (D j))
    {S₀ : Set (Fn Z)} (hS₀ : ∀ x ∈ S₀, x ∈ Reg W₀) (gen : ∀ j, Gen (D j) (S₀ ∪ Set.range fun m => s m * inv (s j)))
    {τ : Fn Z} (hτ : Sc U G W₀ (N * (d + 1)) τ) {W : Z.Opens} (hW : IsLoc W W₀ τ) :
    IsAffineOpen W ∧ Gen W (S₀ ∪ Set.range fun p : T × T => s p.2 * s p.1 ^ d * inv τ) := by sorry
