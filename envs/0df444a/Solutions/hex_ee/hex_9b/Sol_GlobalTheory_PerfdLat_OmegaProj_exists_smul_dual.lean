-- Prove2me | solution 1 for GlobalTheory.PerfdLat.OmegaProj.exists_smul_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:46:09.861854+00:00
-- url     : https://prove2.me/submissions/45136cfd-66b5-42f9-ba62-b1e3acbf80ca

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection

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
theorem _root_.solution {B Y : Type} [CommRing B] [AddCommGroup Y] [Module B Y] {a : B} (ha : IsSMulRegular B a)
    (f : Module.Dual B Y) (hf : ∀ y, ∃ r, a * r = f y) : ∃ g : Module.Dual B Y, ∀ y, a * g y = f y := by
  choose g hg using hf
  refine ⟨{ toFun := g, map_add' := fun x y => ha ?_, map_smul' := fun r x => ha ?_ }, hg⟩
  · change a * g (x + y) = a * (g x + g y)
    rw [hg, mul_add, hg, hg, map_add]
  · change a * g (r • x) = a * (r * g x)
    rw [hg, map_smul, ← hg, smul_eq_mul]
    ring
end GlobalTheory.PerfdLat.OmegaProj
