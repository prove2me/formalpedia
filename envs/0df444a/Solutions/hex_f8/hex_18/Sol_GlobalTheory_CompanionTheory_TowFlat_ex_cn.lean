-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.ex_cn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:55:03.830465+00:00
-- url     : https://prove2.me/submissions/cba8d5b6-b894-4d45-81e5-61495d8f0f9e

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Theorems.hex_0c.hex_74.Thm_GlobalTheory_CompanionTheory_TowFlat_cn_rel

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
variable {A B C : Cx.{1} W} {f : Cx.Hom A B (RingHom.id W)} {g : Cx.Hom B C (RingHom.id W)}
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution (hS : Ses f g) (j : ℕ) (x : C.H j) (h : cn hS j x = 0) : ∃ y, g.mapH j y = x := by
  obtain ⟨z, β, w, rfl, hw, h1, h2⟩ := cn_rel hS j x
  rw [h] at hw
  obtain ⟨a, ha⟩ := mem_B_of_mk w hw
  have hd : B.d j (β - f.f j a) = 0 := by
    rw [map_sub, f.comm, ha, h2, sub_self]
  refine ⟨Submodule.Quotient.mk ⟨_, hd⟩, ?_⟩
  change Submodule.Quotient.mk (g.mapZ j ⟨_, hd⟩) = Submodule.Quotient.mk z
  congr 1
  refine Subtype.ext ?_
  change g.f j (β - f.f j a) = z.1
  rw [map_sub, h1, (hS.2.2 j _).2 ⟨a, rfl⟩, sub_zero]
end GlobalTheory.CompanionTheory.TowFlat
