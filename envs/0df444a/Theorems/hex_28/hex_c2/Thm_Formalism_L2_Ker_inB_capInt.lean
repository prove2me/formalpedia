-- Prove2me | Theorems.hex_28.hex_c2.Thm_Formalism_L2_Ker_inB_capInt
-- name    : Formalism.L2.Ker.inB_capInt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:28:53.220151+00:00
-- url     : https://prove2.me/theorems/28c2f29a-9f67-5b88-b2c1-d61669c1a7af
-- title:
--   Ker: in B cap Int
-- statement:
--   The Ker construction uses the in B cap Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/InterlaceDifferenceShiftInvariant.lean#L3503-L3542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/InterlaceDifferenceShiftInvariant.lean#L3503-L3542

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

theorem Formalism.L2.Ker.inB_capInt {n : ℕ} (lam sg : Fin n → ℕ) (hI : Formalism.BranchingDeterminantCap.Interlace (lamZ lam) (fun i => (sg i : ℤ))) :
    ∃ io : ↥(dualWeyl ℚ n n sg) →ₗ[ℚ] MvPolynomial (Fin (n + 1) × Fin n) ℚ,
      (∀ f, io f ∈ dualWeyl ℚ (n + 1) n lam) ∧
      (∀ (g : Matrix (Fin n) (Fin n) ℚ) (f f' : ↥(dualWeyl ℚ n n sg)),
        (f' : MvPolynomial (Fin n × Fin n) ℚ) = rowAct ℚ g (f : MvPolynomial (Fin n × Fin n) ℚ) →
          io f' = rowAct ℚ (extM ℚ g) (io f)) ∧
      (∀ h : ↥(dualWeyl ℚ n n sg), (h : MvPolynomial (Fin n × Fin n) ℚ) = hw ℚ le_rfl sg →
        io h = ((cCap (lamZ lam) (fun i => (sg i : ℤ)) : ℤ) : ℚ) • xiB ℚ lam sg) ∧
      (∀ v₀ ∈ dualWeyl ℤ n n sg, ∀ hv : map (Int.castRingHom ℚ) v₀ ∈ dualWeyl ℚ n n sg,
        ∃ w₀ : MvPolynomial (Fin (n + 1) × Fin n) ℤ, io ⟨map (Int.castRingHom ℚ) v₀, hv⟩ = map (Int.castRingHom ℚ) w₀) := by sorry
