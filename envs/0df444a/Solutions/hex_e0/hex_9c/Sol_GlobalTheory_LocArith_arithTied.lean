-- Prove2me | solution 1 for GlobalTheory.LocArith.arithTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:47.09195+00:00
-- url     : https://prove2.me/submissions/976f27ef-d531-41f8-8255-ca299a1d22c6

import Mathlib
import Definitions.hex_35.hex_72.Def_Formalism_LocalToGlobal_LocalInduction_BridgeInd
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEqOneOfVEqZero
import Theorems.hex_f7.hex_45.Thm_GlobalTheory_LocArith_v_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.LocArith
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LocArith
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l), Formalism.L2.ArithTied P := fun l _ P =>
  ⟨fun LL x q => v_eq_iff P LL x q⟩
end GlobalTheory.LocArith
