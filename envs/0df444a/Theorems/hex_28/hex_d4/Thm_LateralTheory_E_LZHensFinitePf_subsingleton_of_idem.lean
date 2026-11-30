-- Prove2me | Theorems.hex_28.hex_d4.Thm_LateralTheory_E_LZHensFinitePf_subsingleton_of_idem
-- name    : LateralTheory.E.LZHensFinitePf.subsingleton_of_idem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:28.965877+00:00
-- url     : https://prove2.me/theorems/28d469b3-ff13-5674-9096-7e8f68638831
-- title:
--   LZHens Finite Pf: subsingleton of idem
-- statement:
--   The LZHens Finite Pf construction uses the subsingleton of idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZHensFinitePf.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZHensFinitePf.lean#L38-L47

import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_fd.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LZHensFinitePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.LZHensFinitePf

theorem LateralTheory.E.LZHensFinitePf.subsingleton_of_idem (R : Type) [CommRing R] [IsArtinianRing R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : Subsingleton (PrimeSpectrum R) := by sorry
