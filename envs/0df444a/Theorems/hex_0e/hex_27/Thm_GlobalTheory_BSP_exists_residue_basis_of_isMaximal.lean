-- Prove2me | Theorems.hex_0e.hex_27.Thm_GlobalTheory_BSP_exists_residue_basis_of_isMaximal
-- name    : GlobalTheory.BSP.exists_residue_basis_of_isMaximal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:34.383636+00:00
-- url     : https://prove2.me/theorems/0e27e057-7ffe-5920-9d13-454ad5206f95
-- title:
--   BSP: exists residue basis of is Maximal
-- statement:
--   The BSP construction uses the exists residue basis of is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdealSpanPrimeVariableBasis.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdealSpanPrimeVariableBasis.lean#L10-L21

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTer
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealSpanPrimeVariableBasis
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.exists_residue_basis_of_isMaximal {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (m : Ideal R)
    [hm : m.IsMaximal] (h : m.map f ≠ ⊤) :
    ∃ (ι : Type) (b : ι → A) (i₀ : ι), b i₀ = 1 ∧
      (∀ x : A, ∃ a : ι →₀ R, x - a.sum (fun i y => f y * b i) ∈ m.map f) ∧
      ∀ a : ι →₀ R, a.sum (fun i y => f y * b i) ∈ m.map f → ∀ i, a i ∈ m := by sorry
