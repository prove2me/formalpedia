-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.TrdegLe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:16.797497+00:00
-- url     : https://prove2.me/submissions/2cbbb126-072d-4a5d-83a2-1bf335433f37

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_d7.hex_af.Def_Development_EtaleCohomology_EtaleTrace_TrdegLePf
import Theorems.hex_b9.hex_70.Thm_LateralTheory_EtaleTrace_Cov_kaehler_adjoin_subsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Cardinal IntermediateField.algebraAdjoinAdjoin
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution : TrdegLe := by
  intro k K _ _ _ _
  obtain ⟨b, hbs, hbsp, hbli⟩ := exists_linearIndependent K (Set.range (KaehlerDifferential.D k K))
  rw [KaehlerDifferential.span_range_derivation] at hbsp
  have hpre : ∀ ω : b, ∃ y : K, KaehlerDifferential.D k K y = ω := fun ω => hbs ω.2
  choose t ht using hpre
  set s : Set K := Set.range t
  have himg : KaehlerDifferential.D k K '' s = b := by
    ext ω; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; rw [ht]; exact i.2
    · intro hω; exact ⟨t ⟨ω, hω⟩, ⟨_, rfl⟩, ht _⟩
  have hsub := kaehler_adjoin_subsingleton k K s (by rw [himg, hbsp])
  set L := IntermediateField.adjoin k s
  have : Algebra.FormallyUnramified L K := ⟨hsub⟩
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  have : Algebra.IsSeparable L K := (Algebra.FormallyUnramified.iff_isSeparable L K).mp inferInstance
  have : Algebra.IsAlgebraic (Algebra.adjoin k s) K := Algebra.IsAlgebraic.trans _ L K
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk k s (A := K)
  have h2 : #s ≤ #b := Cardinal.mk_range_le
  have h3 : #b = (Module.finrank K Ω[K⁄k] : Cardinal) := by
    rw [Module.finrank_eq_rank, ← (Module.Basis.mk hbli (le_of_eq (by rw [Subtype.range_coe, hbsp]))).mk_eq_rank'']
  exact h1.trans (h2.trans h3.le)
end LateralTheory.EtaleTrace.Cov
