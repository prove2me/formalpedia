-- Prove2me | solution 1 for GlobalTheory.T.spherical_eigenvector_generates_irreducible_subrepresentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:06:47.934488+00:00
-- url     : https://prove2.me/submissions/9869e437-452d-45b9-9f4a-4674a8d9e07f

import Mathlib
import Definitions.hex_e8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalEigenvectorGeneratesIrreducibleSubrepre
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_ff.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalEigenvectorGeneratesIrreducibleSubrepreStatement
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_e9.hex_41.Thm_GlobalTheory_spherical_eigenvector_generates_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G), IsOpen (K : Set G) → IsCommensurated K → IsUnitarisable ρ → ∀ x : V, x ≠ 0 → x ∈ fixed ρ K → (∀ h ∈ Hecke ℂ K, ∃ c : ℂ, heckeVec ρ K h x = c • x) → ∃ (U : Submodule ℂ V) (hU : ∀ g, ∀ y ∈ U, ρ g y ∈ U) (hx : x ∈ U), IsIrrSmooth (GlobalTheory.PRep.sub ρ U hU) ∧ IsUnitarisable (GlobalTheory.PRep.sub ρ U hU) ∧ ∀ y ∈ fixed (GlobalTheory.PRep.sub ρ U hU) K, ∃ c : ℂ, y = c • (⟨x, hx⟩ : U) := by
  first | exact @GlobalTheory.spherical_eigenvector_generates_irreducible | exact GlobalTheory.spherical_eigenvector_generates_irreducible | (intros; apply GlobalTheory.spherical_eigenvector_generates_irreducible <;> assumption)
end _root_.GlobalTheory.T
