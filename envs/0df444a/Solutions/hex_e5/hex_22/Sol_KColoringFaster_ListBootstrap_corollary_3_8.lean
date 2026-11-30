-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.corollary_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:13:23.271716+00:00
-- url     : https://prove2.me/submissions/16c93ade-5ec2-4ab4-b644-918cc6972475

import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms
import Definitions.hex_62.hex_4f.Def_KColoringFaster_ListBootstrap_TwoBlock
import Theorems.hex_90.hex_d3.Thm_KColoringFaster_ListBootstrap_theorem_3_7
import Definitions.hex_fc.hex_10.Def_KCF_C38X2

open Classical

open KColoringFaster.ListBootstrap CongruencyTU in
theorem solution :
    ∃ (P : Program) (p q : Polynomial ℕ),
      RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
        (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
        (expErr 1) zeroErr ∧
      ∀ (η : ℝ) (J : ListQInstance),
        η * J.I.n ≤ J.supportedQ.card → η * J.I.n ≤ J.supportedR.card →
          ∀ c : Fin (budget p (encListQ J)
              ((2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))) →
              Bool,
            RunBounded P noOracle (extendCoins c) (encListQ J)
              (budget p (encListQ J) ((2 : ℝ) ^ ((1 - η) * J.I.n))) q 0 :=
  cor38_of (cor38_rd theorem_3_7)
