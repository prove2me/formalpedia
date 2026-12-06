-- Prove2me | solution 1 for GlobalTheory.VolRatioFromSecondClause.volumeRatio
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:54.441928+00:00
-- url     : https://prove2.me/submissions/ff529d38-4997-4e65-9e22-2467e5a9d771

import Mathlib
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_70.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatioOfUnfolding
import Definitions.hex_5a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeDensity
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealPlaceMeasures
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EulerProductOfDensities
import Definitions.hex_d3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolIndep
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerp
import Definitions.hex_29.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_Unfolding
import Definitions.hex_60.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeRatio
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_DensityProductClosed_eulerProductOfDensities
import Theorems.hex_eb.hex_82.Thm_GlobalTheory_LatticeDensityClosed_selfDualLatticeDensity
import Theorems.hex_0e.hex_31.Thm_GlobalTheory_RealPlaceMeasuresProof_realPlaceMeasures
import Theorems.hex_ba.hex_a1.Thm_GlobalTheory_UnfoldingObj_unfolding
import Theorems.hex_0c.hex_b2.Thm_GlobalTheory_UnitPerp_unitVectorPerp
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_UnitVectorPerpCompare_unitVectorPerp_iff
import Theorems.hex_58.hex_84.Thm_GlobalTheory_VolIndepClosed_volIndep
import Theorems.hex_31.hex_f0.Thm_GlobalTheory_VolRatioUnfold_volumeRatio_of_unfolding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace GlobalTheory.UnitPerpObj
theorem unitVectorPerp (D : Formalism.BasicNotions.D7) : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements.UnitVectorPerp D :=
  (GlobalTheory.UnitVectorPerpCompare.unitVectorPerp_iff D).1 (GlobalTheory.UnitPerp.unitVectorPerp D)
end GlobalTheory.UnitPerpObj
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolRatioFromSecondClause
theorem solution : (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsHermND σ J → Formalism.MainNotions.StandardLattice.SW1b2 F E σ M J) → ∀ D : Formalism.BasicNotions.D7, Formalism.MainNotions.RT.MassRatioUnderVolume D := by
  exact fun hSW D =>
    GlobalTheory.VolRatioUnfold.volumeRatio_of_unfolding GlobalTheory.LatticeDensityClosed.selfDualLatticeDensity
      GlobalTheory.RealPlaceMeasuresProof.realPlaceMeasures GlobalTheory.DensityProductClosed.eulerProductOfDensities
      GlobalTheory.VolIndepClosed.volIndep GlobalTheory.UnitPerpObj.unitVectorPerp GlobalTheory.UnfoldingObj.unfolding hSW D
