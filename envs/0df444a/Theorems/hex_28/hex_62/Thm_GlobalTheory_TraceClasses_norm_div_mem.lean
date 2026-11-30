-- Prove2me | Theorems.hex_28.hex_62.Thm_GlobalTheory_TraceClasses_norm_div_mem
-- name    : GlobalTheory.TraceClasses.norm_div_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:12:59.724551+00:00
-- url     : https://prove2.me/theorems/2862f1b9-4254-520e-a99d-6dcec3affb06
-- title:
--   Trace Classes: norm div mem
-- statement:
--   The Trace Classes construction uses the norm div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L376-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L376-L396

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)

theorem GlobalTheory.TraceClasses.norm_div_mem {B : Module.Basis (Fin r) E (Fld P)} {b : Module.Basis (Fin r) (maximalRealSubfield E) (plus P)}
    (hB : ∀ i, B i = b i) (k : Type) [Field k] [Algebra (maximalRealSubfield E) k] {G : Matrix (Fin r) (Fin r) E}
    {δ : (maximalRealSubfield E)ˣ} (hδ : ((δ : (maximalRealSubfield E)) : E) * (gramRat P B 1).det = G.det)
    {x : (k ⊗[(maximalRealSubfield E)] plus P)ˣ} (h : Isometric P k G x) :
    Units.map (Algebra.norm k : _ →* _) x / QuadSymbol.toUnits (maximalRealSubfield E) k δ ∈ normGroup (maximalRealSubfield E) E k := by sorry
