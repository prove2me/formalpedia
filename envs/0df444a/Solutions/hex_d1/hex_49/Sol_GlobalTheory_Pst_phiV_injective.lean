-- Prove2me | solution 1 for GlobalTheory.Pst.phiV_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:57.639732+00:00
-- url     : https://prove2.me/submissions/1b2260ae-14b9-4084-ad25-c5e339a077d9

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Theorems.hex_6b.hex_cb.Thm_GlobalTheory_Pst_phiSt_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
  (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {LL V}
namespace GlobalTheory.Pst
theorem _root_.solution : Function.Injective (phiV P LL V) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := V) (phiSt P).toLinearMap (phiSt_injective P)
end GlobalTheory.Pst
