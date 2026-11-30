-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.colB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:41.726947+00:00
-- url     : https://prove2.me/submissions/900ad260-b347-4e13-9b77-121bbe12426d

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_c0.hex_93.Thm_CrystallineSemistableComparison_Auxfm_unsign
import Theorems.hex_8d.hex_ad.Thm_CrystallineSemistableComparison_Auxfm_sgl_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R]
variable (K : DCx.{w} R)
variable {K} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution {k q : ℕ} (v : L.X k q) (hv : v ∈ (L.col k).B q) :
    ∃ w ∈ Bf L (k + q), ∀ p' q', p' ≤ k → w p' q' = L.sgl k q v p' q' := by
  cases q with
  | zero =>
    have : v = 0 := (Submodule.mem_bot R).1 hv
    refine ⟨0, Submodule.zero_mem _, fun p' q' _ => ?_⟩
    rw [this, map_zero]
  | succ q =>
    obtain ⟨u, rfl⟩ := hv
    refine ⟨L.D ((-1 : ℤ) ^ k • L.sgl k q u), ?_, fun p' q' hp => ?_⟩
    · show _ ∈ (L.T (k + q)).map L.D
      exact ⟨_, zsmul_mem (sgl_mem L rfl u) _, rfl⟩
    · rw [map_zsmul, L.D_sgl, smul_add, unsign, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        L.sgl_ne _ (Or.inl (by omega)), smul_zero, zero_add]
end CrystallineSemistableComparison.Auxfm
