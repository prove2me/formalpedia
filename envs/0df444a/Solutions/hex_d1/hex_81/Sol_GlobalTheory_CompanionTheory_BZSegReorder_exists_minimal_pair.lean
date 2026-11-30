-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegReorder.exists_minimal_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:46:41.343183+00:00
-- url     : https://prove2.me/submissions/134aaf09-7f4e-4472-aeb6-7d4ae48e466b

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegReorder
namespace GlobalTheory.CompanionTheory.BZSegReorder
theorem _root_.solution {h : ℕ} (R : Fin h → Fin h → Prop) (hex : ∃ a b, a < b ∧ R a b) :
    ∃ a b, a < b ∧ R a b ∧ ∀ c, a < c → c < b → ¬ R c b := by
  classical
  have ex : ∃ d : ℕ, ∃ a b : Fin h, a < b ∧ R a b ∧ b.1 - a.1 = d := by
    obtain ⟨a, b, hab, hR⟩ := hex
    exact ⟨_, a, b, hab, hR, rfl⟩
  obtain ⟨d, ⟨a, b, hab, hR, hd⟩, hmin⟩ :
      ∃ d : ℕ, (∃ a b : Fin h, a < b ∧ R a b ∧ b.1 - a.1 = d) ∧
        ∀ m < d, ¬ ∃ a b : Fin h, a < b ∧ R a b ∧ b.1 - a.1 = m :=
    ⟨Nat.find ex, Nat.find_spec ex, fun m hm => Nat.find_min ex hm⟩
  refine ⟨a, b, hab, hR, fun c hac hcb hc => hmin (b.1 - c.1) ?_ ⟨c, b, hcb, hc, rfl⟩⟩
  have h1 : a.1 < c.1 := hac
  have h2 : c.1 < b.1 := hcb
  omega
end GlobalTheory.CompanionTheory.BZSegReorder
