-- Prove2me | solution 1 for Formalism.L2.DIV.pairingBInvariant_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:37:00.614273+00:00
-- url     : https://prove2.me/submissions/0129998e-a264-4d81-aaff-33b9c2bd5839

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_DIV_pairBK_apply
import Theorems.hex_54.hex_19.Thm_Formalism_L2_DIV_pairingBInvariantK_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution : PairBInv := by
  intro E K _ _ ι _ n emb lam γ x y
  rw [pairBK_apply, pairBK_apply]
  exact pairingBInvariantK_holds K ι n lam (embGL emb γ) x.1 y.1
end Formalism.L2.DIV
