-- Prove2me | Theorems.hex_0b.hex_96.Thm_GlobalTheory_DecoClassCount_exists_determining_lattice
-- name    : GlobalTheory.DecoClassCount.exists_determining_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:22:45.228527+00:00
-- url     : https://prove2.me/theorems/0b96a8c7-94bf-58c6-8bb1-4ba24b7da8e9
-- title:
--   Deco Class Count: exists determining lattice
-- statement:
--   The Deco Class Count construction uses the exists determining lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeterminingLattice.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeterminingLattice.lean#L76-L96

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_9c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetDecoSetLatticeReps
import Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeterminingLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.DecoClassCount
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
omit [StarRing E]

theorem GlobalTheory.DecoClassCount.exists_determining_lattice (P : HeightOneSpectrum (𝓞 E)) (N : Submodule (𝓞 E) (Sp E n))
    (hN : Submodule.IsLattice E N) :
    ∃ v : Fin n → Sp E n, ∀ φ ψ, IsLocForm P N φ → IsLocForm P N ψ → (∀ i, φ (v i) = ψ (v i)) →
      ∀ x ∈ N, φ x = ψ x := by sorry
