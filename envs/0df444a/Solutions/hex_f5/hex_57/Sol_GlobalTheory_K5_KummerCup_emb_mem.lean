-- Prove2me | solution 1 for GlobalTheory.K5.KummerCup.emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:40:18.040221+00:00
-- url     : https://prove2.me/submissions/50c76204-da6b-430e-a7a1-79fee8a5ce1c

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_a0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogCombinationFiniteLevelStatement
import Definitions.hex_6c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainCupProductCongruenceStatement
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HodgeTateCupKummerClassesEqDlogDeterminant
import Theorems.hex_9d.hex_ed.Thm_GlobalTheory_K5_KummerCup_map_mk_mem
import Theorems.hex_86.hex_1e.Thm_GlobalTheory_K5_KummerCup_zeta_mem
import Theorems.hex_ad.hex_1c.Thm_GlobalTheory_K5_KummerCup_qq_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.KummerCup
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.KummerCup
theorem _root_.solution {T : Tower p Ω} {n : ℕ} {ι : On p n →ₐ[O0 p] Ω} (hι : IsEmb T n ι) (x : On p n) :
    ι x ∈ integralClosure (O0 p) Ω :=
  map_mk_mem ι _ (by rw [hι.1]; exact zeta_mem T n) (by rw [hι.2]; exact qq_mem T n) x
end GlobalTheory.K5.KummerCup
