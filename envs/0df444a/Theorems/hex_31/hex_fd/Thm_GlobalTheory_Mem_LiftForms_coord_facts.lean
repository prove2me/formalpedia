-- Prove2me | Theorems.hex_31.hex_fd.Thm_GlobalTheory_Mem_LiftForms_coord_facts
-- name    : GlobalTheory.Mem.LiftForms.coord_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:49:04.792292+00:00
-- url     : https://prove2.me/theorems/31fda83b-54c6-56bc-bd44-a3fdbe657352
-- title:
--   Lift Forms: coord facts
-- statement:
--   The Lift Forms construction uses the coord facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeMulVec.lean#L311-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanRangeMulVec.lean#L311-L379

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
variable {σ : K →+* ℂ} {H M ML : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M] [AddCommGroup ML] [Module K ML]

theorem GlobalTheory.Mem.LiftForms.coord_facts (h : BlockHyp B ℓ v0 s) (hZ : ∀ g, ∀ f ∈ Z, B.r g f ∈ Z)
    (j : B.S.Forms →ₛₗ[σ] H) (hj : ∀ f g : B.S.Forms, inner ℂ (j f) (j g) = σ (B.S.csum f g))
    (Kθ : Submodule ℂ H) (hz1 : ∀ f ∈ Z, j f ∈ Kθᗮ) (hz2 : ∀ w, (∀ f ∈ Z, inner ℂ (j f) w = 0) → w ∈ Kθ)
    (eV : M →ₗ[ℂ] H) (hn : ∀ x, ‖eV x‖ ^ 2 = (Nat.card ℓ.P : ℝ) * ‖x‖ ^ 2)
    (hr : LinearMap.range eV = Submodule.span ℂ (j '' lvlForms B.S B.r ℓ.P ℓ.ψ))
    (eM : M →ₗ[ℂ] M) (hid : eM ∘ₗ eM = eM) (hsa : eM.IsSymmetric)
    (he : ∀ x f, eV x = j f → eV (eM x) = j (B.S.gaOp B.r (idemOf ℓ.X) f))
    (J : (Fin (B.S.lvlDim B.r ℓ.P ℓ.ψ) → K) →ₛₗ[σ] M) (hJ : ∀ x, eV (J x) = j (lvlForm B.S B.r ℓ.P ℓ.ψ x)) :
    (∀ x y, inner ℂ (J x) (J y) = σ (hform (B.S.lvlH B.r ℓ.P ℓ.ψ) x y)) ∧
    (∀ x, eM (J x) = J (B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) *ᵥ x)) ∧
    (Kθ.comap eV)ᗮ ⊓ LinearMap.range eM = Submodule.span ℂ (Set.range fun k => J (B.lE ℓ Z *ᵥ Pi.single k 1)) ∧
    (∀ y, eM ((Kθ.comap eV)ᗮ.starProjection y) = ((Kθ.comap eV)ᗮ ⊓ LinearMap.range eM).starProjection y) ∧
    ∀ x, ((Kθ.comap eV)ᗮ ⊓ LinearMap.range eM).starProjection (J x) = J (B.lE ℓ Z *ᵥ (B.lPr ℓ Z *ᵥ x)) := by sorry
