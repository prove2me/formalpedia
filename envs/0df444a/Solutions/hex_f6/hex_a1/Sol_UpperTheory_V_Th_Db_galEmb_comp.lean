-- Prove2me | solution 1 for UpperTheory.V.Th.Db.galEmb_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T16:11:18.700907+00:00
-- url     : https://prove2.me/submissions/bf3c21e0-25ed-47d0-95fe-d04ced8bb3ee

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_22.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_MatrixIrreducibility_IrrOfMatIrr
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
open scoped Matrix
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open UpperTheory UpperTheory.V UpperTheory.V.Th UpperTheory.V.Th.Db
namespace UpperTheory.V.Th.Db
theorem _root_.solution (K L Ω : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω] (s : G L Ω) :
    galEmb ℚ K Ω (galEmb K L Ω s) = galEmb ℚ L Ω s := rfl
end UpperTheory.V.Th.Db
