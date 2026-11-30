-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Iw.admitted.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:26.119486+00:00
-- url     : https://prove2.me/submissions/aa35e092-e16f-4c7a-9374-772a30539609

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_18.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Iw
variable {O L ι : Type} [CommRing O] [Field L] [Algebra O L] [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.Jp.Iw
namespace admitted
theorem _root_.solution (T : Finset ι) : admitted O T (1 : GL ι L) :=
  ⟨⟨1, map_one _⟩, fun v _ => by simp⟩
end admitted
end GlobalTheory.CompanionTheory.Jp.Iw
