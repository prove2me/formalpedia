-- Prove2me | Theorems.hex_37.hex_b4.Thm_GlobalTheory_SplitInterDet_nnnorm_det_inter
-- name    : GlobalTheory.SplitInterDet.nnnorm_det_inter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:15:20.844053+00:00
-- url     : https://prove2.me/theorems/37b40287-e660-5309-9e51-bf116dbcef54
-- title:
--   Split Inter Det: nnnorm det inter
-- statement:
--   The Split Inter Det construction uses the nnnorm det inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoublingNormDetSplitPlaceLatticeIntersection.lean#L78-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoublingNormDetSplitPlaceLatticeIntersection.lean#L78-L123

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitInterDet
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.SplitInterDet.nnnorm_det_inter {a x : GL (Fin n) (Fv F v)} {d : Fin n → (Fv F v)ˣ} (hd : IsElemDiv x d)
    (H : ∀ u : Fin n → Fv F v, ((∀ i, u i ∈ v.adicCompletionIntegers F) ∧
      ∀ i, ((x⁻¹).1 *ᵥ u) i ∈ v.adicCompletionIntegers F) ↔ ∀ i, ((a⁻¹).1 *ᵥ u) i ∈ v.adicCompletionIntegers F) :
    ‖a.1.det‖₊ = ∏ i, min ‖(d i : Fv F v)‖₊ 1 := by sorry
