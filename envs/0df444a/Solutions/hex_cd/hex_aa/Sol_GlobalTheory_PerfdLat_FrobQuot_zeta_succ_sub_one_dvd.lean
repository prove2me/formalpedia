-- Prove2me | solution 1 for GlobalTheory.PerfdLat.FrobQuot.zeta_succ_sub_one_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:26.001484+00:00
-- url     : https://prove2.me/submissions/09a6d305-641b-4aa4-9fac-158c84444519

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
import Theorems.hex_42.hex_27.Thm_ReciprocityTheory_PGsh_Ainf_zeta_succ_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)
namespace GlobalTheory.PerfdLat.FrobQuot
theorem _root_.solution (n : ℕ) : zeta S.ε (n + 1) - 1 ∣ zeta S.ε n - 1 := by
  have h := sub_one_dvd_pow_sub_one (zeta S.ε (n + 1)) p
  rwa [zeta_succ_pow] at h
end GlobalTheory.PerfdLat.FrobQuot
