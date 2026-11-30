-- Prove2me | Theorems.hex_36.hex_25.Thm_GlobalTheory_SplitHeckeLabel_exists_divisor_basis
-- name    : GlobalTheory.SplitHeckeLabel.exists_divisor_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:40.274363+00:00
-- url     : https://prove2.me/theorems/3625a5d2-33e5-5931-9561-ddba0f9121e8
-- title:
--   Split Hecke Label: exists divisor basis
-- statement:
--   The Split Hecke Label construction uses the exists divisor basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoordLattice.lean#L267-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoordLattice.lean#L267-L376

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeElementaryDivisors
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfValued
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix Formalism.L2.Theta
  Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitHeckeLabel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" F => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F

theorem GlobalTheory.SplitHeckeLabel.exists_divisor_basis (h2 : Module.finrank F E = 2)
    (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) (hf : ∀ e, σ e = e → ∃ f, algebraMap F E f = e)
    (v : HeightOneSpectrum (𝓞 F)) (e : (𝔸 F) ⊗[F] E) (α : 𝔸 F) (h1 : e * e = e) (h0 : e * sigR (𝔸 F) σ e = 0)
    (hs : e + sigR (𝔸 F) σ e = algebraMap (𝔸 F) _ α) (hv : evalV F v α = 1)
    (hw : ∀ w, w ≠ v → evalV F w α = 0) (P : HeightOneSpectrum (𝓞 E))
    (hP : ∀ x : 𝓞 E, x ≠ 0 → (x ∈ P.asIdeal ↔ e * inclR (𝔸 F) ((x : E)⁻¹) ∉ intA F E))
    (ϖ : 𝓞 E) (hϖ : ϖ ∈ P.asIdeal) (hϖ2 : ϖ ∉ P.asIdeal ^ 2) {n k : ℕ} (hk : k ≤ n)
    (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG) (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (m m' : Matrix (Fin n) (Fin n) ((𝔸 F) ⊗[F] E)) (hm : m * m' = 1)
    (hin : ∀ y ∈ latHat F E (L : Set (Fin n → E)), (fun a => e * m.mulVec y a) ∈ latHat F E (L : Set (Fin n → E)))
    (hout : ∀ y ∈ latHat F E (L : Set (Fin n → E)), ∃ z ∈ latHat F E (L : Set (Fin n → E)),
      (fun a => e * (inclR (𝔸 F) (ϖ : E) * y a)) = fun a => e * m.mulVec z a)
    (u u' : (𝔸 F) ⊗[F] E) (hu : u ∈ intA F E) (hu' : u' ∈ intA F E) (huu : e * u * u' = e)
    (hdet : e * m.det = e * inclR (𝔸 F) (ϖ : E) ^ k * u) (d : Fin n → ℤ)
    (hd : ∀ i, d i = if i.1 < n - k then 0 else -1) :
    ∃ B : Matrix (Fin n) (Fin n) ((𝔸 F) ⊗[F] E),
      (∀ z : Fin n → (𝔸 F) ⊗[F] E, (∀ i, z i ∈ intA F E) →
        (fun a => e * B.mulVec z a) ∈ latHat F E (L : Set (Fin n → E))) ∧
      (∀ y ∈ latHat F E (L : Set (Fin n → E)), ∃ z : Fin n → (𝔸 F) ⊗[F] E, (∀ i, z i ∈ intA F E) ∧
        (fun a => e * y a) = fun a => e * B.mulVec z a) ∧
      (∀ y ∈ latHat F E (L : Set (Fin n → E)), ∃ z : Fin n → (𝔸 F) ⊗[F] E, (∀ i, z i ∈ intA F E) ∧
        (fun a => e * m'.mulVec y a) = fun a => e * B.mulVec (fun i => inclR (𝔸 F) ((ϖ : E) ^ d i) * z i) a) ∧
      (∀ z : Fin n → (𝔸 F) ⊗[F] E, (∀ i, z i ∈ intA F E) → ∃ y ∈ latHat F E (L : Set (Fin n → E)),
        (fun a => e * m'.mulVec y a) = fun a => e * B.mulVec (fun i => inclR (𝔸 F) ((ϖ : E) ^ d i) * z i) a) := by sorry
