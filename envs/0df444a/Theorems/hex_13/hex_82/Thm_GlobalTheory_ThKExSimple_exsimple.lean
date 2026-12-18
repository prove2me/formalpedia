-- Prove2me | Theorems.hex_13.hex_82.Thm_GlobalTheory_ThKExSimple_exsimple
-- name    : GlobalTheory.ThKExSimple.exsimple
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T05:04:25.133652+00:00
-- url     : https://prove2.me/theorems/1382c26d-1274-50e8-bd80-e17c44030adf
-- title:
--   Th KEx Simple: exsimple
-- statement:
--   The Th KEx Simple construction uses the exsimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxThetaVanishingLocal.lean#L28-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxThetaVanishingLocal.lean#L28-L78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_16.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSubgroupUnitaryPointsSupportedAtPlaStatement
import Definitions.hex_7a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormInvariantQuotientDefiniteStatement
import Definitions.hex_0b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOrbitSmoothVectorFiniteStatement
import Definitions.hex_d0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalSmoothVectorStatement
import Definitions.hex_cf.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleExistsInvariantPairingStatement
import Definitions.hex_97.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalStabiliserInvarianceStatement
import Definitions.hex_d3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.ThKExSimple

theorem GlobalTheory.ThKExSimple.exsimple : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om (GlobalTheory.ThK.PolData B G.M) N → (∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, G.M.I om Ψ = 0 → Ψ ∈ N) → ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, ∃ S : Submodule ℂ (GlobalTheory.ThK.Fn F a (a + a')), S ≤ GlobalTheory.ThK.PolData B G.M ∧ GlobalTheory.ThKLocSS.IsSimpleOver (GlobalTheory.ThKLocSS.opsAt om v) N S := by sorry
