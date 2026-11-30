-- Prove2me | Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
-- name    : GlobalTheory.AmpleLocal.Sc.extend
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:08:39.490332+00:00
-- url     : https://prove2.me/theorems/2fba391c-74b8-4137-a371-b475a122926b
-- title:
--   Sc: extend
-- statement:
--   The Sc construction uses the extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L325-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L325-L384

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

theorem GlobalTheory.AmpleLocal.Sc.extend [CompactSpace Z] [QuasiSeparatedSpace Z] (hT : ∀ i j, G i * inv (G j) ∈ Reg (U i ⊓ U j))
    {W : Z.Opens} {f : Fn Z} (hf : f ∈ Reg ⊤) (hW : IsLoc W ⊤ f) {n : ℕ} {F : Fn Z} (h : Sc U G W n F) :
    ∃ k : ℕ, ∃ σ, Sc U G ⊤ n σ ∧ ∀ z ∈ W, σ z = f z ^ k * F z := by sorry
