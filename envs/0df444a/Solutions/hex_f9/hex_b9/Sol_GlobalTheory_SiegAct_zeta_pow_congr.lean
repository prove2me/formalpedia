-- Prove2me | solution 1 for GlobalTheory.SiegAct.zeta_pow_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:11.879332+00:00
-- url     : https://prove2.me/submissions/8ac85218-30ef-4052-9533-be9b7b76c24e

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_d1.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_DenseGenericOfFlat
import Definitions.hex_72.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycAwayHomComplex
import Definitions.hex_aa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectOddLevelRigid
import Definitions.hex_28.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectLoweredLevelStatement
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLevelChangeBySymplecticSimilitudeStatement
import Definitions.hex_8a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectPullbackLevelPowerCalculusStatement
import Definitions.hex_e3.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticSimilitudeInvertibleModNStatement
import Definitions.hex_6b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowSection
import Definitions.hex_4c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilySimilitudeGroupActionFreeTransitive
import Theorems.hex_8c.hex_0a.Thm_GlobalTheory_BaseRing_zeta_pow
import Theorems.hex_b0.hex_4e.Thm_GlobalTheory_FullSiegel_isPrimitiveRoot_map
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_62.hex_bd.Thm_GlobalTheory_PtTie_IsSymAct_pow_eq_one
import Theorems.hex_6e.hex_6d.Thm_GlobalTheory_PtTie_IsTransPull_pow_eq_one
import Theorems.hex_dd.hex_37.Thm_GlobalTheory_TestValuation_isPrimitiveRoot_map
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_TorsRootParam_isPrimitiveRoot_map
import Theorems.hex_8c.hex_42.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_pow_eq_one
import Theorems.hex_32.hex_95.Thm_GlobalTheory_UU_CubWeil_pow_eq_one
import Theorems.hex_27.hex_16.Thm_GlobalTheory_ZV_TorsBasis_pow_eq_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SiegAct
variable {h n N : ℕ} {F : SFam h N (zetaAway N)} {j : cycAway n →+* cycAway N}
namespace GlobalTheory.SiegAct
theorem _root_.solution (hN : N ≠ 0) {K : Type} [Field K] (β : cycAway N →+* K) {a b : ℕ}
    (e : β (zetaAway N) ^ a = β (zetaAway N) ^ b) : zetaAway N ^ a = zetaAway N ^ b := by
  have hp := isPrimitiveRoot_map hN β
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  rw [pow_eq_pow_mod a hp.pow_eq_one, pow_eq_pow_mod b hp.pow_eq_one] at e
  rw [pow_eq_pow_mod a (zeta_pow hN), pow_eq_pow_mod b (zeta_pow hN),
    hp.pow_inj (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) e]
end GlobalTheory.SiegAct
