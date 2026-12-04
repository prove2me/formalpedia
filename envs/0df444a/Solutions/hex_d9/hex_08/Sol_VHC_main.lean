-- Prove2me | solution 1 for VHC.main
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T15:33:38.236335+00:00
-- url     : https://prove2.me/submissions/592e4af7-7c28-4456-9a5f-e122b92d8337
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bb.hex_6c.Thm_VHC_kemeny_ccdc_star
import Theorems.hex_4d.hex_14.Thm_VHC_kemeny_ccac
import Theorems.hex_dc.hex_8a.Thm_VHC_kemenyPrime_ccav
import Theorems.hex_91.hex_2e.Thm_VHC_young_ccdv
import Theorems.hex_4a.hex_6b.Thm_VHC_young_ccav
import Theorems.hex_64.hex_c1.Thm_VHC_dodgson_ccdc
import Theorems.hex_54.hex_b0.Thm_VHC_dodgson_ccac

open VHC

/-- Assemble the seven electoral-control completeness milestones. -/
theorem solution :
    Sigma2PQ (CCDCStar KemenyWinner) ∧
    Sigma2PQ (CCAC KemenyWinner) ∧
    Sigma2PQ (CCAV false KemenyWinner) ∧
    Sigma2PQ (CCDV YoungWinner) ∧
    Sigma2PQ (CCAV true YoungWinner) ∧
    Sigma2PQ (CCDC DodgsonWinner) ∧
    Sigma2PQ (CCAC DodgsonWinner) :=
  ⟨kemeny_ccdc_star, kemeny_ccac, kemenyPrime_ccav, young_ccdv,
    young_ccav, dodgson_ccdc, dodgson_ccac⟩
