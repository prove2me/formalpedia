-- Prove2me | Theorems.hex_3b.hex_b9.Thm_GlobalTheory_MajTransport_uat_inv
-- name    : GlobalTheory.MajTransport.uat_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:33:14.478959+00:00
-- url     : https://prove2.me/theorems/3bb92a95-5a62-5453-847c-71143d7f982e
-- title:
--   Maj Transport: uat inv
-- statement:
--   The Maj Transport construction uses the uat inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealMapsRelevantSpace.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealMapsRelevantSpace.lean#L54-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryEquivStatement
import Definitions.hex_f9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanWeilOperatorTransportsHeisenbergLineDStatement
import Definitions.hex_11.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryUniqueStatement
import Definitions.hex_98.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationUnitaryCompatStatement
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsRelevantSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.MajTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {X : Spc F E n}

theorem GlobalTheory.MajTransport.uat_inv {a : UA σ X.J} (ha : a ∈ UAt σ X (evI F)) : a⁻¹ ∈ UAt σ X (evI F) := by sorry
