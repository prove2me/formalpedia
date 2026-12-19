-- Prove2me | Theorems.hex_35.hex_79.Thm_GlobalTheory_HilbertThetaSeries_LatBasis_exists_alpha
-- name    : GlobalTheory.HilbertThetaSeries.LatBasis.exists_alpha
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:21:15.083285+00:00
-- url     : https://prove2.me/theorems/3579534f-6c88-511e-a29f-b1b2b843499f
-- title:
--   Lat Basis: exists alpha
-- statement:
--   The Lat Basis construction uses the exists alpha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L209-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRealMatrixForLatticeAndDualWithDet.lean#L209-L244

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_bd.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsRealMatrixForLatticeAndDualWithDet
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_41.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_Cell_exists_alpha
import Theorems.hex_fa.hex_b3.Thm_GlobalTheory_ThetaInValues_exists_alpha
import Theorems.hex_7c.hex_2c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_SplitIso_exists_alpha
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.LatBasis
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [DecidableEq (InfinitePlace F)]

theorem GlobalTheory.HilbertThetaSeries.LatBasis.exists_alpha (ω : Module.Basis (InfinitePlace F) ℚ F)
    (hω : ∀ x : F, IsIntegral ℤ x ↔ ∃ n : InfinitePlace F → ℤ, x = ∑ w, (n w : F) * ω w) (a : F) (ha : a ≠ 0) :
    ∃ α : (InfinitePlace F × κ → ℤ) ≃ aL κ a, ∀ m, (α m : κ → F) = a • fun j => ∑ w, (m (w, j) : F) * ω w := by sorry
