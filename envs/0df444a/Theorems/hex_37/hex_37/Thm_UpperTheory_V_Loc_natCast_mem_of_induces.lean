-- Prove2me | Theorems.hex_37.hex_37.Thm_UpperTheory_V_Loc_natCast_mem_of_induces
-- name    : UpperTheory.V.Loc.natCast_mem_of_induces
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:33:41.389052+00:00
-- url     : https://prove2.me/theorems/37378877-580f-5533-9837-efa8319ca029
-- title:
--   Loc: nat Cast mem of induces
-- statement:
--   The Loc construction uses the nat Cast mem of induces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/LaGlob.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/LaGlob.lean#L15-L22

import Definitions.hex_21.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTotallyImaginaryPadicSqrt
import Definitions.hex_b9.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsLocallyAlgebraicTransferOfPlaceIso
import Definitions.hex_e7.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaHecke
import Definitions.hex_80.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaArtin
import Definitions.hex_5c.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_QuadraticTwists_ExBridge
import Definitions.hex_78.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_QuadraticTwists_ExPlaceIso
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceEqOfContEmbCompEq
import Definitions.hex_fa.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamAndJumpsRankOneLAdicCharacter
import Definitions.hex_50.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeGtTwoBounds
import Definitions.hex_d0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Loc

theorem UpperTheory.V.Loc.natCast_mem_of_induces {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ}
    [Fact l.Prime] {A : ValuationSubring Ω} {w : Plc F} (h : IsPlaceOver A w) {O : Type} [CommRing O] [Algebra ℤ_[l] O]
    [TopologicalSpace O] (Bw : LocBridge l F Ω (Dec (F := F) A) O) (hj : GlobalTheory.Pst.Induces Bw) :
    ((l : ℕ) : 𝓞 F) ∈ w.asIdeal := by sorry
