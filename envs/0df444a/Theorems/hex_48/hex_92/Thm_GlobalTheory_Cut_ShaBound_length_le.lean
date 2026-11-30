-- Prove2me | Theorems.hex_48.hex_92.Thm_GlobalTheory_Cut_ShaBound_length_le
-- name    : GlobalTheory.Cut.ShaBound.length_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:40:18.053646+00:00
-- url     : https://prove2.me/theorems/4892f302-7d91-52c9-a55c-4eda5ff064f1
-- title:
--   Sha Bound: length le
-- statement:
--   The Sha Bound construction uses the length le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCyclotomicBlockCocyclesLeSha.lean#L71-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCyclotomicBlockCocyclesLeSha.lean#L71-L98

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
variable {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]

theorem GlobalTheory.Cut.ShaBound.length_le {C S : Type} [AddCommGroup C] [Module O C] [Module ℤ_[l] C] [IsScalarTower ℤ_[l] O C]
    [AddCommGroup S] [Module ℤ_[l] S] (B : Submodule O C) (Ψ : C →ₗ[ℤ_[l]] (Fin (finrank ℤ_[l] O) → S))
    (h : ∀ x, Ψ x = 0 → x ∈ B) :
    Module.length O C ≤ Module.length O B +
      Module.length O (O ⧸ Ideal.span {(l : O)}) * Module.length ℤ_[l] S := by sorry
