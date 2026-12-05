-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.flat_quo
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:47.158988+00:00
-- url     : https://prove2.me/submissions/96cf5610-b1ce-4779-9a6c-345a1f55bb5c

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_surj
import Theorems.hex_9b.hex_37.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
variable {l : ℕ}
theorem solution {L : Cx.{1} W} {m : ℕ} (hL : FlatL l (m + 1) L) : FlatL l m (quo l L m) := by
  intro i
  refine ⟨fun x => ?_, fun a b h x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := prj_surj (l := l) L m i x
    rw [← map_smul]
    exact (prj_zero L m i _).2 ⟨y, rfl⟩
  · obtain ⟨y, rfl⟩ := prj_surj (l := l) L m i x
    rw [← map_smul] at hx
    obtain ⟨t, ht⟩ := mem_lp.1 ((prj_zero L m i _).1 hx)
    have h1 : ((l : W) ^ b) • (y - ((l : W) ^ a) • t) = 0 := by
      rw [smul_sub, ← ht, smul_smul, ← pow_add, add_comm b a, h, sub_self]
    obtain ⟨s, hs⟩ := mem_lp.1 ((hL i).2 (a + 1) b (by omega) _ h1)
    refine mem_lp.2 ⟨(prj l L m).f i (t + (l : W) • s), ?_⟩
    rw [← map_smul]
    congr 1
    rw [smul_add, smul_smul, ← pow_succ, hs]
    abel
