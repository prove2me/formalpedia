-- Prove2me | solution 1 for Formalism.IndefR.CxPass.LevelOperators.opF_goodAt_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:46:32.05988+00:00
-- url     : https://prove2.me/submissions/69221f0f-d91d-4fe3-ae99-c8bcfba98b66

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_f0.hex_7f.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_mul
import Theorems.hex_cd.hex_d6.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_smul
import Theorems.hex_2f.hex_3d.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_single
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_45.hex_3c.Thm_Formalism_L2_DIV_idemOf_central
import Theorems.hex_26.hex_ee.Thm_Formalism_L2_DIV_single_mul_lvlIdem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G] {F : Type} [AddCommGroup F] [Module K F]
namespace Formalism.IndefR.CxPass.LevelOperators
theorem _root_.solution (r : Representation K G F) (Xc : Finset (G → K)) (hX : ∀ χ ∈ Xc, IsAbsIrrChar χ)
    (P : Subgroup G) (ψ : P →* Kˣ) (h : P) (x : F) (hx : x ∈ LinearMap.range (opF r (goodAt Xc P ψ))) :
    r (h : G) x = ((ψ h : Kˣ) : K) • x := by
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
  have key : MonoidAlgebra.single (h : G) (1 : K) * goodAt Xc P ψ = ((ψ h : Kˣ) : K) • goodAt Xc P ψ := by
    show MonoidAlgebra.single (h : G) (1 : K) * (idemOf Xc * lvlIdem P ψ) =
      ((ψ h : Kˣ) : K) • (idemOf Xc * lvlIdem P ψ)
    rw [← mul_assoc, idemOf_central Xc hX, mul_assoc, single_mul_lvlIdem, mul_smul_comm]
  have hy := LinearMap.congr_fun (congrArg (opF r) key) y
  rw [opF_mul, opF_smul, opF_single] at hy
  exact hy
end Formalism.IndefR.CxPass.LevelOperators
