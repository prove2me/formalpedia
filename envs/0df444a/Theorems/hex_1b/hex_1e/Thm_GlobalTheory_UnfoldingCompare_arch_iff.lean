-- Prove2me | Theorems.hex_1b.hex_1e.Thm_GlobalTheory_UnfoldingCompare_arch_iff
-- name    : GlobalTheory.UnfoldingCompare.arch_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:12:13.646711+00:00
-- url     : https://prove2.me/theorems/1b1ed6b3-3957-5826-99c2-42d2f167d852
-- title:
--   Unfolding Compare: arch iff
-- statement:
--   The Unfolding Compare construction uses the arch iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L152-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L152-L185

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct
variable {P Q P' Q' : ℕ} {T : Type}

theorem GlobalTheory.UnfoldingCompare.arch_iff (hc : P' + Q' + 1 = P + Q) (xr : T → Fin P ⊕ Fin Q → ℂ)
    (hx : ∀ ρ, star (xr ρ) ⬝ᵥ Formalism.UG.Jpq P Q *ᵥ xr ρ ≠ 0)
    (m' : Measure (T → UpqT P' Q')) (m : Measure (T → UpqT P Q)) {Y : Type} (R : Y → Prop)
    (K : ∀ j : (T → UpqT P' Q') →* (T → UpqT P Q), Measure (IndefiniteRowSideFullHecke.LatticeTensorUnfolding.RCosets j) → Y → Prop) :
    (AllSome (fun j : T → (UpqT P' Q' →* UpqT P Q) => ∀ ρ, IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsStabEmb (xr ρ) (j ρ)) fun j =>
      AllSome (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsQuotientMeasure (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.piEmb j) m' m) fun ν =>
      AllSome R fun y => K (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.piEmb j) ν y) ↔
    (AllSome (fun C : T → Matrix (Fin P ⊕ Fin Q) (Fin P' ⊕ Fin Q') ℂ =>
      ∀ ρ, (C ρ)ᴴ * Formalism.UG.Jpq P Q * C ρ = Formalism.UG.Jpq P' Q' ∧
        ((C ρ)ᴴ * Formalism.UG.Jpq P Q) *ᵥ xr ρ = 0) fun C =>
      AllSome (fun j : (T → UpqT P' Q') →* (T → UpqT P Q) =>
        ∀ b ρ, UpqT.mat (j b ρ) * C ρ = C ρ * UpqT.mat (b ρ) ∧
          UpqT.mat (j b ρ) *ᵥ xr ρ = xr ρ) fun j =>
      AllSome R fun y => AllSome (IndefiniteRowSideFullHecke.LatticeTensorUnfolding.IsQuotMeasure j m m') fun ν => K j ν y) := by sorry
