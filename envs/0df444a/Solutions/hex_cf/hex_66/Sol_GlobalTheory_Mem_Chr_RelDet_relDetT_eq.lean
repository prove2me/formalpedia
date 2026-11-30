-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.RelDet.relDetT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:44:48.890478+00:00
-- url     : https://prove2.me/submissions/5fa97f72-c69e-4497-814b-9ceedf8f147c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjQuotientOfRationalUnitaryDeterminantMa
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_ce.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeLatticeDeterminantClassLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.RelDet
open IdlFact
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.Mem.Chr.RelDet
theorem _root_.solution (N : ℕ) (M M' : Submodule (𝓞 H.E) (Fin N → H.E)) :
    relDetT H N M M' = QuotientGroup.mk (QuotientGroup.mk (repI H N M M')) := rfl
end GlobalTheory.Mem.Chr.RelDet
