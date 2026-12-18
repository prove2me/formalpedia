-- Prove2me | solution 1 for GlobalTheory.T.exists_p_divisible_group_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T04:13:25.510275+00:00
-- url     : https://prove2.me/submissions/fd45c47c-9152-42ea-8d2a-bf8aab7cff27

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivisibleGroupModel
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_78.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivisibleGroupModelStatement
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_GroupBplus_Aff_exists_pDivGroup_isModel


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ h : ℕ, (∀ n, Nat.card (Tors G (p ^ n) K) = p ^ (n * h)) → ∃ (GG : PDivGroup p R) (θ : TorsionMap G GG), GG.height = h ∧ IsModel K θ := by
  first | exact @GlobalTheory.GroupBplus.Aff.exists_pDivGroup_isModel | exact GlobalTheory.GroupBplus.Aff.exists_pDivGroup_isModel | (intros; apply GlobalTheory.GroupBplus.Aff.exists_pDivGroup_isModel <;> assumption)
end _root_.GlobalTheory.T
