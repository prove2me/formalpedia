-- Prove2me | solution 1 for GlobalTheory.T.cartan_exchange_unimodular_inert_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:39:13.820101+00:00
-- url     : https://prove2.me/submissions/c8342d6f-7169-482a-9471-ad242be95635

import Mathlib
import Definitions.hex_9a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartanExchangeUnimodularInertPrime
import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_f0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartanExchangeUnimodularInertPrimeStatement
import Theorems.hex_b4.hex_3f.Thm_GlobalTheory_CartanInertPf_cartanInert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (n : ℕ), CartanInert E n := by
  first | exact @GlobalTheory.CartanInertPf.cartanInert | exact GlobalTheory.CartanInertPf.cartanInert | (intros; apply GlobalTheory.CartanInertPf.cartanInert <;> assumption)
end _root_.GlobalTheory.T
