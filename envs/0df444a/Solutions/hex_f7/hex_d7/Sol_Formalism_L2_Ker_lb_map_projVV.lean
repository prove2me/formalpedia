-- Prove2me | solution 1 for Formalism.L2.Ker.lb_map_projVV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:21:49.651155+00:00
-- url     : https://prove2.me/submissions/fcc9e932-a1e9-449f-9a08-87c2392fdbea

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_cf.hex_ad.Thm_Formalism_L2_Ker_lb_fockB_map
import Theorems.hex_76.hex_aa.Thm_Formalism_L2_Ker_lb_fockB_zero_right
import Theorems.hex_87.hex_85.Thm_Formalism_L2_Ker_lb_fockB_add_right
import Theorems.hex_31.hex_00.Thm_Formalism_L2_Ker_lb_fockB_smul_right
import Theorems.hex_9c.hex_55.Thm_Formalism_L2_Ker_lb_proj_spec
import Theorems.hex_7b.hex_a4.Thm_Formalism_L2_Ker_lb_proj_unique
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b1.hex_b7.Thm_Formalism_L2_DIV_baseChangeSpace_holds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K')
variable {ι : Type} [Fintype ι]
namespace Formalism.L2.Ker
theorem _root_.solution [CharZero K] [CharZero K'] {n : ℕ} (lam : ι → DomWeight n) (p : Pol K ι n) :
    map j ((projVV lam p : VV K lam) : Pol K ι n) = ((projVV lam (map j p) : VV K' lam) : Pol K' ι n) := by
  symm
  apply lb_proj_unique (K := K') lam (map j p) _ (((baseChangeSpace_holds K K' j ι n lam).1 _).1 (projVV lam p).2)
  intro v hv
  rw [← (baseChangeSpace_holds K K' j ι n lam).2] at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    rw [lb_fockB_map, lb_fockB_map, lb_proj_spec lam p w hw]
  | zero => rw [lb_fockB_zero_right, lb_fockB_zero_right]
  | add y y' _ _ h1 h2 => rw [lb_fockB_add_right, lb_fockB_add_right, h1, h2]
  | smul c y _ h1 => rw [lb_fockB_smul_right, lb_fockB_smul_right, h1]
end Formalism.L2.Ker
