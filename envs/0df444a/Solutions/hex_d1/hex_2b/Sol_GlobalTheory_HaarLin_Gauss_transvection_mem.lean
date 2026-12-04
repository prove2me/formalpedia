-- Prove2me | solution 1 for GlobalTheory.HaarLin.Gauss.transvection_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:03:44.791156+00:00
-- url     : https://prove2.me/submissions/77e36a25-b429-49c3-80fd-6a5cb00bcce4

import Mathlib
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulVecOfMemTD
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableRangeOneDetUnitElementary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HaarLin
open GlobalTheory GlobalTheory.HaarLin GlobalTheory.HaarLin.Gauss
open Matrix
variable {R : Type} [CommRing R]
namespace GlobalTheory.HaarLin.Gauss
theorem _root_.solution {κ : Type} [Fintype κ] [DecidableEq κ] {i j : κ} (h : i ≠ j) (c : R) :
    transvection i j c ∈ TD R κ :=
  Submonoid.subset_closure (Or.inl ⟨i, j, c, h, rfl⟩)
end GlobalTheory.HaarLin.Gauss
