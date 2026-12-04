-- Prove2me | solution 1 for GlobalTheory.MemLoc.FrobLaws.gal_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:56:00.724811+00:00
-- url     : https://prove2.me/submissions/c295a6a2-50d2-440d-bcea-f82393d27753

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Theorems.hex_02.hex_c1.Thm_GlobalTheory_MemLoc_FrobLaws_endo_root
import Theorems.hex_6b.hex_c9.Thm_GlobalTheory_MemLoc_FrobLaws_galK_res
import Theorems.hex_1d.hex_2e.Thm_GlobalTheory_MemLoc_FrobLaws_norm_root
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_MemLoc_FrobLaws_res_inj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FrobLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Polynomial
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.MemLoc.FrobLaws
theorem _root_.solution (h : GQ l) {m : ℕ} (hm : 0 < m) (hlm : ¬ l ∣ m) :
    ∃ n : ℕ, ∀ ζ : Om l, ζ ^ m = 1 → h ζ = ζ ^ (l ^ n) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Om l) m
  let a : OO l := ⟨ξ, (norm_root hm hξ.pow_eq_one).le⟩
  have ha : a ^ m = 1 := Subtype.ext hξ.pow_eq_one
  obtain ⟨n, hn⟩ := endo_root l (galK h) (a := res a) hm hlm (by rw [← map_pow, ha, map_one])
  rw [galK_res, ← map_pow] at hn
  have h1 := res_inj hm hlm (by rw [← map_pow, ha, map_one])
    (by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]) hn
  have h2 : h ξ = ξ ^ (l ^ n) := congrArg Subtype.val h1
  refine ⟨n, fun ζ hζ => ?_⟩
  obtain ⟨i, -, rfl⟩ := hξ.eq_pow_of_pow_eq_one hζ
  rw [map_pow, h2, ← pow_mul, ← pow_mul, mul_comm]
end GlobalTheory.MemLoc.FrobLaws
