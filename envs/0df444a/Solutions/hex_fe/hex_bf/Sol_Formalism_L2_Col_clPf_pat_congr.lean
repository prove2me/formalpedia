-- Prove2me | solution 1 for Formalism.L2.Col.clPf_pat_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:28:25.135948+00:00
-- url     : https://prove2.me/submissions/f7315f6c-198e-45ba-ab18-f9a63bf8f3de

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
theorem _root_.solution {X Y : ℕ → ℕ → k} {N A : ℕ} (hrA : r ≤ A) (hAN : A ≤ N) (h : ∀ p p', p < N → p' < A → X p p' = Y p p')
    (hX : clPfPat k₀ rS r t N A X) : clPfPat k₀ rS r t N A Y := by
  refine ⟨fun p' hp' => ?_, fun p p' hp hp' hne hnz => hX.2 p p' hp hp' hne (by rw [h p p' hp hp']; exact hnz)⟩
  rw [← h p' p' (by omega) (by omega)]
  exact hX.1 p' hp'
end Formalism.L2.Col
