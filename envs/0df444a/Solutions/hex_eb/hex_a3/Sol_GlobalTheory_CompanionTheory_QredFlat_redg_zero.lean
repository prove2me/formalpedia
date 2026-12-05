-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.redg_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:35:20.669937+00:00
-- url     : https://prove2.me/submissions/96796035-57c7-46af-902a-8e8a2cbf6756

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_surj
import Theorems.hex_9b.hex_37.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_zero
import Theorems.hex_37.hex_60.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_prj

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
theorem solution (L : Cx.{1} W) {b m : ℕ} (h : b ≤ m) (i : ℕ) (w : (quo l L m).X i) :
    (redg l L h).f i w = 0 ↔ w ∈ lpow (W := W) l ((quo l L m).X i) b := by
  obtain ⟨y, rfl⟩ := prj_surj (l := l) L m i w
  constructor
  · intro hw
    obtain ⟨t, rfl⟩ := mem_lp.1 ((prj_zero L b i y).1 hw)
    exact mem_lp.2 ⟨(prj l L m).f i t, (map_smul _ _ _).symm⟩
  · intro hw
    obtain ⟨s, hs⟩ := mem_lp.1 hw
    obtain ⟨t, rfl⟩ := prj_surj (l := l) L m i s
    rw [← hs, map_smul, redg_prj, ← map_smul]
    exact (prj_zero L b i _).2 ⟨t, rfl⟩
