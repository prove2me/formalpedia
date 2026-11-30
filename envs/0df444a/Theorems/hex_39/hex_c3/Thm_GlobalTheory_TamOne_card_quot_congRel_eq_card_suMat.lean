-- Prove2me | Theorems.hex_39.hex_c3.Thm_GlobalTheory_TamOne_card_quot_congRel_eq_card_suMat
-- name    : GlobalTheory.TamOne.card_quot_congRel_eq_card_suMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:00:14.31404+00:00
-- url     : https://prove2.me/theorems/39c3766c-ab9c-5bf8-ba66-f15b19205abd
-- title:
--   Tam One: card quot cong Rel eq card su Mat
-- statement:
--   The Tam One construction uses the card quot cong Rel eq card su Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L99-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean#L99-L190

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_af.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne

theorem GlobalTheory.TamOne.card_quot_congRel_eq_card_suMat : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (h : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)), Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (Fv (maximalRealSubfield E) v) (cj E)) (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) * JR (F := maximalRealSubfield E) (Fv (maximalRealSubfield E) v) Gᵀ * (h : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) = 1 → (∀ z : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E, z ∈ latLoc (maximalRealSubfield E) Λ v ↔ ∀ i, (((h⁻¹ : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) *ᵥ z) i ∈ intLoc (maximalRealSubfield E) E v) → (∀ z : Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E, z ∈ latLoc (maximalRealSubfield E) (extIdeal v • Λ) v ↔ ∀ i, ∃ t ∈ (extIdeal v).map (intLocIncl (E := E) v), ((t : intLoc (maximalRealSubfield E) E v) : Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E) = (((h⁻¹ : GL (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) : Matrix (Fin r) (Fin r) (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) *ᵥ z) i) → ∀ ρ : intLoc (maximalRealSubfield E) E v →+* 𝓞 E ⧸ extIdeal v, (∀ z, ρ z = 0 ↔ z ∈ (extIdeal v).map (intLocIncl v)) → (∀ z, ρ (intLocConj v z) = resConj v (ρ z)) → (∀ g ∈ suMat (𝓞 E ⧸ extIdeal v) (resConj v) r, ∃ g' ∈ suMat (intLoc (maximalRealSubfield E) E v) (intLocConj v) r, g'.map ρ = g) → Nat.card (Quot (congRel (cj E) Gᵀ Λ v (extIdeal v))) = Nat.card (suMat (𝓞 E ⧸ extIdeal v) (resConj v) r) := by sorry
