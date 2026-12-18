-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.finite_tors_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:37:17.097209+00:00
-- url     : https://prove2.me/submissions/b4d35d50-d0b7-4f66-9a77-857b250919be

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPrechartStatement
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroupStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_d7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartTranslateOrderStatement
import Definitions.hex_8b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderComultiplication
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij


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
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution {K : Type} [Field K] [Algebra R K] (Idx : Type) [Finite Idx] (q : Idx → PrimeSpectrum R)
    (c : ∀ i, PreChart G N (q i)) (hcov : ∀ z : Tors G N K, ∃ i, Set.range z.1.left ⊆ (c i).W)
    (hfin : ∀ i, Finite ((c i).C →ₐ[R] K)) : Finite (Tors G N K) := by
  have h : (Set.univ : Set (Tors G N K)) ⊆ ⋃ i, Set.range (fun ψ : (c i).C →ₐ[R] K => torsMap ψ (c i).j) := by
    intro z _
    obtain ⟨i, hi⟩ := hcov z
    obtain ⟨ψ, -, hψ⟩ := ((c i).bij K).surjOn hi
    exact Set.mem_iUnion.2 ⟨i, ψ, hψ⟩
  exact Set.finite_univ_iff.1 ((Set.finite_iUnion fun i => Set.finite_range _).subset h)
end GlobalTheory.GroupBplus.Aff
