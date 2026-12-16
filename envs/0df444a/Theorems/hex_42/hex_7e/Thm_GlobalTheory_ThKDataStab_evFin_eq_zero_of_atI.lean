-- Prove2me | Theorems.hex_42.hex_7e.Thm_GlobalTheory_ThKDataStab_evFin_eq_zero_of_atI
-- name    : GlobalTheory.ThKDataStab.evFin_eq_zero_of_atI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:27.906758+00:00
-- url     : https://prove2.me/theorems/427e82f3-adee-55bd-94ec-ed3fa3e79c2a
-- title:
--   Th KData Stab: ev Fin eq zero of at I
-- statement:
--   The Th KData Stab construction uses the ev Fin eq zero of at I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaExistsData.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaExistsData.lean#L45-L55

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ed.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponentsStatement
import Definitions.hex_e9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoTypeStableArchimedeanStatement
import Definitions.hex_5c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalActionAtSpecialPlaceStatement
import Definitions.hex_d7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFockStatement
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_1f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThKDataStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKDataStab.evFin_eq_zero_of_atI {z : AF F} (hz : At (evI F) z) (v : Pl F) : evFin F v z = 0 := by sorry
