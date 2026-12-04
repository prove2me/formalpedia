-- Prove2me | solution 1 for GlobalTheory.ColPeriod.EntQ.exists_fIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:14.919145+00:00
-- url     : https://prove2.me/submissions/d1fec002-665e-4c5a-b70f-6972bd994c03

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory.GO.ChRoot GlobalTheory.TopStep
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.EntQ
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.ColPeriod.EntQ
theorem _root_.solution {k₀ c n l : ℕ} (hk : k₀ ≤ n) (hl : l < n + c) : ∃ s, s < n + c ∧ LocE.fIdx k₀ c n s = l := by
  refine ⟨LocE.fPos k₀ c n l, ?_, ?_⟩
  · unfold LocE.fPos
    split_ifs <;> omega
  · unfold LocE.fIdx LocE.fPos
    split_ifs <;> omega
end GlobalTheory.ColPeriod.EntQ
