-- Prove2me | Theorems.hex_02.hex_d6.Thm_GlobalTheory_StabOrbit_exists_stab_act_eq
-- name    : GlobalTheory.StabOrbit.exists_stab_act_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:47:59.670943+00:00
-- url     : https://prove2.me/theorems/02d65892-e11e-579c-81d6-98dc7ade0c02
-- title:
--   Stab Orbit: exists stab act eq
-- statement:
--   The Stab Orbit construction uses the exists stab act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StabTransitiveOfLemmas.lean#L153-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StabTransitiveOfLemmas.lean#L153-L184

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerCompletions
import Definitions.hex_44.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeActions
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas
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
open GlobalTheory GlobalTheory.StabOrbit
open scoped TensorProduct Pointwise Matrix
open NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}

theorem GlobalTheory.StabOrbit.exists_stab_act_eq (H : SelfDualLatticeActions.SelfDualLatticeLemmas) (h : IsCMExt F E σ)
    (hu : SelfDualLatticeOrthogonalParts.UnramifiedAtFinite F E) (hM : 1 ≤ M) (hJ : IsHermND σ J)
    {L : Submodule (𝓞 E) (Fin M → E)} (hL : SelfDualLatticeOrthogonalParts.IsSelfDualLattice σ J L) {β : F}
    (hβ : β = 1 ∨ β = -1) {y y' : Fin M → Af F ⊗[F] E}
    (hy : y ∈ latHat F E (L : Set (Fin M → E))) (hy' : y' ∈ latHat F E (L : Set (Fin M → E)))
    (qy : qR (Af F) σ J y = algebraMap F (Af F) β) (qy' : qR (Af F) σ J y' = algebraMap F (Af F) β) :
    ∃ k ∈ SelfDualLatticeOrthogonalParts.stabHat σ J (L : Set (Fin M → E)), SelfDualLatticeOrthogonalParts.actVec σ J k y = y' := by sorry
