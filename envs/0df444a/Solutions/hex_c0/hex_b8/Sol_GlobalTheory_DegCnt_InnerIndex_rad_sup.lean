-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.rad_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:08:13.190277+00:00
-- url     : https://prove2.me/submissions/d222e944-8de5-4227-a938-041743ea58cf

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open GlobalTheory.UnimodQuot GlobalTheory.DegCnt.Kill
variable (H : HermSpace K V) {X X' : Submodule K V} {Λ : Submodule (𝓞 K) V}
  (hX : ∀ x ∈ X, ∀ y ∈ X, H.B x y = 0) (hX' : ∀ x ∈ X', ∀ y ∈ X', H.B x y = 0)
  (hr : ∀ x ∈ X, (∀ y ∈ X', H.B x y = 0) → x ∈ X') (hr' : ∀ x ∈ X', (∀ y ∈ X, H.B x y = 0) → x ∈ X)
omit [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
include hX hX' hr hr'
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution : ∀ x ∈ X ⊔ X', (∀ y ∈ X ⊔ X', H.B x y = 0) ↔ x ∈ X ⊓ X' := by
  intro x hx
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have h1 : a ∈ X' := hr a ha fun y hy => by
      simpa [hX' b hb y hy] using h y (Submodule.mem_sup_right hy)
    have h2 : b ∈ X := hr' b hb fun y hy => by
      simpa [hX a ha y hy] using h y (Submodule.mem_sup_left hy)
    exact ⟨add_mem ha h2, add_mem h1 hb⟩
  · rintro ⟨h1, h2⟩ y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, hX x h1 a ha, hX' x h2 b hb, add_zero]
end GlobalTheory.DegCnt.InnerIndex
