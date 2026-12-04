-- Prove2me | solution 1 for Formalism.L2.Col.clPf_top_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:28:25.813085+00:00
-- url     : https://prove2.me/submissions/ac8bb92f-b6d9-48a5-a351-589bac96ee5f

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {A : ℕ} {X Y : ℕ → ℕ → k} (h : ∀ p p', p < A → p' < A → X p p' = Y p p') : clPfTop A X = clPfTop A Y := by
  ext s s'
  exact h _ _ s.2 s'.2
end Formalism.L2.Col
