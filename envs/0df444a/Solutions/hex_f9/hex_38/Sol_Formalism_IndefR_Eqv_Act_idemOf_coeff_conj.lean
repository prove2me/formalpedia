-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.idemOf_coeff_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:46.981465+00:00
-- url     : https://prove2.me/submissions/df081b58-59bf-42a6-bafb-e70f17e13158

import Definitions.hex_14.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PrincipalLevelAction
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
import Theorems.hex_98.hex_d8.Thm_Formalism_IndefR_Eqv_Act_isAbsIrrChar_conj
import Theorems.hex_66.hex_d3.Thm_P2M_Formalism_IndefR_Eqv_Act_chiIdem_coeff__563dce3e33d8
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Idem
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
theorem idemOf_coeff' (X : Finset (G → K)) (t : G) :
    (idemOf X).coeff t = ∑ χ ∈ X, χ 1 / (Fintype.card G : K) * χ t⁻¹ := by
  simp [idemOf, MonoidAlgebra.coeff_sum, chiIdem_coeff']
end Idem
end Formalism.IndefR.Eqv.Act
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
theorem solution (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (g t : G) :
    (idemOf X).coeff (g * t * g⁻¹) = (idemOf X).coeff t := by
  rw [idemOf_coeff', idemOf_coeff']
  refine Finset.sum_congr rfl fun χ hχ => ?_
  have : (g * t * g⁻¹)⁻¹ = g * t⁻¹ * g⁻¹ := by group
  rw [this, isAbsIrrChar_conj (hX χ hχ)]
