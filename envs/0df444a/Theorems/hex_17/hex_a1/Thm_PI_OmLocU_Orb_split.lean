-- Prove2me | Theorems.hex_17.hex_a1.Thm_PI_OmLocU_Orb_split
-- name    : PI.OmLocU.Orb.split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:32:21.632077+00:00
-- url     : https://prove2.me/theorems/17a1e448-3f9e-59be-8396-b754f74a2528
-- title:
--   Orb: split
-- statement:
--   The Orb construction uses the split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean#L192-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean#L192-L220

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
import Definitions.hex_16.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.OmLocU.Orb.split (hS : OSub (E := E) v)
    (hM : ∀ c ∈ OEv (E := E) v, ∀ y ∈ latLoc (E := E) v Λ, c • y ∈ latLoc (E := E) v Λ)
    (hsd : IsSDLoc σ J v Λ) {a : ℕ} (X : TupV (E := E) v n a)
    (hX : X ∈ LamT v Λ a) (w : Fv F v ⊗[F] E) (hw0 : w ∈ OEv (E := E) v)
    (hw : (gramR (Fv F v) σ J X).det * w = 1) (x : Fin n → Fv F v ⊗[F] E) (hx : x ∈ latLoc (E := E) v Λ) :
    ∃ c : Fin a → Fv F v ⊗[F] E, (∀ i, c i ∈ OEv (E := E) v) ∧
      x - ∑ k, c k • X k ∈ PerpL σ J v Λ X := by sorry
