-- Prove2me | Theorems.hex_42.hex_a5.Thm_UpperTheory_V_Ws_Ch_curve
-- name    : UpperTheory.V.Ws.Ch.curve
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:29:45.73048+00:00
-- url     : https://prove2.me/theorems/42a593a1-9d68-51ca-b162-ed116d776945
-- title:
--   Ch: curve
-- statement:
--   The Ch construction uses the curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ValuationCharacters/ConstOfFinite.lean#L153-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ValuationCharacters/ConstOfFinite.lean#L153-L218

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_a2.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedList
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClChain
import Definitions.hex_09.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CmOfRegular
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_e5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NicePrimeEx
import Definitions.hex_e5.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_CurveNorm
import Definitions.hex_c7.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ValuationCharacters_ConstOfFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Ch

theorem UpperTheory.V.Ws.Ch.curve (l : ℕ) [Fact l.Prime] (O R : Type) [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
    [CharP (ResidueField O) l] [CommRing R] [Algebra O R] [IsCO O R] (p : Ideal R) (hp : p.IsPrime)
    (hd : ringKrullDim (R ⧸ p) = 1) (hm : ∀ a ∈ maximalIdeal O, algebraMap O R a ∈ p) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra O K) (j : R →ₐ[O] PowerSeries K),
      (∀ x, j x = 0 ↔ x ∈ p) ∧ ∀ x ∈ maximalIdeal R, PowerSeries.constantCoeff (j x) = 0 := by sorry
