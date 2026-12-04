-- Prove2me | solution 1 for GlobalTheory.PerfdLat.OmegaProj.xi_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:05.03146+00:00
-- url     : https://prove2.me/submissions/a8685094-fa07-40e7-96db-d48fb7fe110a

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Theorems.hex_80.hex_98.Thm_GlobalTheory_PerfdLat_OmegaProj_mu_regular
import Theorems.hex_95.hex_41.Thm_GlobalTheory_PerfdLat_OmegaProj_xi_mul_muN_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.OmegaProj
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.PerfdLat.OmegaProj
theorem _root_.solution (S : CycPerfd p) : IsSMulRegular (Ainf p S.R) (xi S.ε) :=
  IsSMulRegular.of_mul (a := muN S 1) (by rw [mul_comm, xi_mul_muN_one]; exact mu_regular S)
end GlobalTheory.PerfdLat.OmegaProj
