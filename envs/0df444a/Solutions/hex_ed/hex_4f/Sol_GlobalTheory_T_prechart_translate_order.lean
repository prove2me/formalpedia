-- Prove2me | solution 1 for GlobalTheory.T.prechart_translate_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T02:58:21.623422+00:00
-- url     : https://prove2.me/submissions/107fab7b-c8ff-4110-9ad9-37174f5e82c0

import Mathlib
import Definitions.hex_56.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartTranslateOrder
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartTranslateOrderStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6a.hex_27.Thm_GlobalTheory_GroupBplus_Aff_exists_extend_zero_mem_ord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (q : PrimeSpectrum R) (c : PreChart G N q), c.IsGrp → ∀ (s₀ : Tors G N K) (u : c.C), ∃ (k : ℕ) (g : Tors G N K → K), g ∈ ord G N K ∧ (∀ ψ : c.C →ₐ[R] K, g (s₀ * torsMap ψ c.j) = algebraMap R K c.r ^ k * ψ u) ∧ ∀ x, (∀ ψ : c.C →ₐ[R] K, x ≠ s₀ * torsMap ψ c.j) → g x = 0 := by
  first | exact @GlobalTheory.GroupBplus.Aff.exists_extend_zero_mem_ord | exact GlobalTheory.GroupBplus.Aff.exists_extend_zero_mem_ord | (intros; apply GlobalTheory.GroupBplus.Aff.exists_extend_zero_mem_ord <;> assumption)
end _root_.GlobalTheory.T
