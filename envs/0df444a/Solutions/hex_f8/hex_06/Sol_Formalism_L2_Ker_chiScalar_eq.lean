-- Prove2me | solution 1 for Formalism.L2.Ker.chiScalar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:49:22.245685+00:00
-- url     : https://prove2.me/submissions/1a7125c5-65af-43bc-acfb-8dd71661c1d2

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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable {G : Type} [CommGroup G]
namespace Formalism.L2.Ker
theorem _root_.solution (mt chi : G →* ℂˣ) (N N' : ℕ) (x x' : G) : chiScalar mt chi N N' x x' = (mt x)⁻¹ * mt x' := by
  have hz : ∀ (k : ℤ) (y : G), (chi ^ k) y = chi y ^ k := fun k y => rfl
  unfold chiScalar
  rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, hz, hz, zpow_neg, zpow_neg]
  generalize chi x ^ (((N' / 2 : ℕ) : ℤ)) = c
  generalize chi x' ^ (((N / 2 : ℕ) : ℤ)) = d
  generalize mt x = a
  generalize mt x' = b
  calc a⁻¹ * c⁻¹ * (b * d) * (c * d⁻¹) = (a⁻¹ * b) * (c⁻¹ * c) * (d * d⁻¹) := by ac_rfl
    _ = a⁻¹ * b := by rw [inv_mul_cancel, mul_inv_cancel, mul_one, mul_one]
end Formalism.L2.Ker
