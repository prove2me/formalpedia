-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOfTest.splitOver_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:09:56.60258+00:00
-- url     : https://prove2.me/submissions/f9a8002f-bb7c-4173-85df-237b75649f80

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf
import Theorems.hex_ca.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_factor
import Theorems.hex_7d.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_spec_inj
import Theorems.hex_64.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_isCptGen_id
import Theorems.hex_9e.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_spec_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOfTest
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
namespace GlobalTheory.CompanionTheory.Ar.TowerOfTest
theorem _root_.solution (F K : Type) [Field F] [Field K] (j : F →+* K) :
    SplitOver (Spec.map (CommRingCat.ofHom j)) (RingHom.id F) ↔ ∀ a : K, IsAlgebraic ℤ a → a ∈ j.range := by
  constructor
  · intro h a ha
    exact h K (𝟙 _) j (isCptGen_id K) (by simp) a ha
  · intro h Ω _ ξ cst hξ hs a ha
    obtain ⟨i, hi⟩ := factor ξ hξ (𝟙 _) (Subsingleton.elim (α := PrimeSpectrum K) _ _)
    have e : i.comp cst = j := by
      apply spec_inj
      have : Spec.map (CommRingCat.ofHom j) = Spec.map (CommRingCat.ofHom i) ≫ ξ ≫ Spec.map (CommRingCat.ofHom j) := by
        rw [← Category.assoc, ← hi, Category.id_comp]
      rw [this, hs, ← Spec.map_comp]
      rfl
    obtain ⟨b, hb⟩ := h (i a) (ha.algHom i.toIntAlgHom)
    refine ⟨b, i.injective ?_⟩
    rw [← hb, ← e]; rfl
end GlobalTheory.CompanionTheory.Ar.TowerOfTest
