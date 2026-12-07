-- Prove2me | Theorems.hex_13.hex_3d.Thm_GlobalTheory_ConjCartan_piInf_inclR
-- name    : GlobalTheory.ConjCartan.piInf_inclR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:55:42.148281+00:00
-- url     : https://prove2.me/theorems/133de5da-4e72-572c-b0d0-02023a695eac
-- title:
--   Conj Cartan: pi Inf incl R
-- statement:
--   The Conj Cartan construction uses the pi Inf incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanInvolutionSystemsConjArchimedeanUnitary.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanInvolutionSystemsConjArchimedeanUnitary.lean#L108-L109

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionConjOfPosDef
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_fa.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAtInfinityAdeleWithComplexComponeStatement
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedAtInfinityAdeleEqZeroOfComplexComponentStatement
import Definitions.hex_8f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConjStatement
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionSystemsConjArchimedeanUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ConjCartan
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ConjCartan.piInf_inclR {w : InfinitePlace F} (τ : EmbOver E w) (x : E) : piInf τ (inclR (F := F) (AF F) x) = τ.1 x := by sorry
