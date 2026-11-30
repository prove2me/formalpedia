-- Prove2me | solution 1 for GlobalTheory.K5.KummerCup.kum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:34:50.499495+00:00
-- url     : https://prove2.me/submissions/8aadbc06-f72a-44d8-bda4-80b5dc962018

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_a0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogCombinationFiniteLevelStatement
import Definitions.hex_6c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainCupProductCongruenceStatement
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HodgeTateCupKummerClassesEqDlogDeterminant
import Theorems.hex_d9.hex_f7.Thm_GlobalTheory_K5_KummerCup_pp_ne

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
theorem _root_.solution {T : Tower p Ω} {n : ℕ} {r : Ω} (hr : r ≠ 0) {a : Gal p Ω → ZMod (p ^ n)}
    (ha : IsKum T n (Gn T n) r a) {g h : Gal p Ω} (hg : g ∈ Gn T n) (hh : h ∈ Gn T n)
    (e : h r = g r) : a h = a g := by
  haveI : NeZero (p ^ n) := ⟨pp_ne n⟩
  rw [ha g hg, ha h hh] at e
  exact ZMod.val_injective _
    ((T.prim n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ hr e))
end GlobalTheory.K5.KummerCup
