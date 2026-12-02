-- Prove2me | solution 1 for UpperTheory.V.Pr.pointEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:26:04.749889+00:00
-- url     : https://prove2.me/submissions/11d0b06f-a71a-45d7-b53a-73489bb93d11

import Definitions.hex_8c.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SecondThirdPrimeConditionTransferAlt
import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Definitions.hex_d5.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ZpowWNe
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_78.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PointEx
import Theorems.hex_57.hex_8e.Thm_UpperTheory_V_Pr_pointEx_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.overlappingInstances false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V
namespace UpperTheory.V.Pr
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [UpperTheory.V.Fr.IsCoef l O] [Algebra ℤ_[l] O] (F : UpperTheory.V.Fr.Frame l (IsLocalRing.ResidueField O)) (n : ℕ) (T : UpperTheory.V.Pr.Setup F n), T.PointEx := by
  intro l _ O _ _ _ _ _ F n T Φ hΦ x L p hp hd hl
  have h0 := T.lne
  refine UpperTheory.V.Pr.pointEx_of_le T Φ hΦ x L p hp hd fun a ha => ?_
  haveI := hp
  have h1 : (l : O) ∈ p.comap (algebraMap O L.R) := by
    rw [Ideal.mem_comap, map_natCast]
    exact hl
  have h2 : (p.comap (algebraMap O L.R)).IsMaximal :=
    IsPrime.to_maximal_ideal fun h => h0 (by rwa [h, Ideal.mem_bot] at h1)
  rw [← eq_maximalIdeal h2] at ha
  exact ha
end UpperTheory.V.Pr
