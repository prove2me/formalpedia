-- Prove2me | solution 1 for Formalism.L2.Ker.inB_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:50:29.578177+00:00
-- url     : https://prove2.me/submissions/f15ba0e9-5a0c-42a9-97bb-e26ba1da5e79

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
import Theorems.hex_a4.hex_77.Thm_Formalism_L2_Ker_inB_map_zmon
import Theorems.hex_06.hex_c4.Thm_Formalism_L2_Ker_inB_map_emb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap
namespace Formalism.L2.Ker
theorem _root_.solution {n : ℕ} (lam b : Fin n → ℕ) (f : MvPolynomial (Fin n × Fin n) ℤ) (G : BP ℤ n)
    (h : bmLift ℤ n lam b f G) : bmLift ℚ n lam b (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) G) := by
  refine ⟨dualWeylMap ℤ ℚ (Int.castRingHom ℚ) (n + 1) n lam G h.1, ?_, ?_⟩
  · intro d hd
    apply h.2.1
    intro h0
    apply hd
    rw [coeff_map, h0, map_zero]
  · have e : map (Int.castRingHom ℚ) G - zmon ℚ n b * emb ℚ n (map (Int.castRingHom ℚ) f) =
        map (Int.castRingHom ℚ) (G - zmon ℤ n b * emb ℤ n f) := by
      rw [map_sub, map_mul, inB_map_zmon, inB_map_emb]
    rw [e]
    intro m hm
    exact h.2.2 m (MvPolynomial.support_map_subset _ _ hm)
end Formalism.L2.Ker
