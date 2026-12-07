-- Prove2me | Theorems.hex_33.hex_96.Thm_GlobalTheory_ThetaSobolevBase_memLp_pureA
-- name    : GlobalTheory.ThetaSobolevBase.memLp_pureA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:46.04679+00:00
-- url     : https://prove2.me/theorems/33968ce4-152b-5d2d-8dbd-81f157008253
-- title:
--   Theta Sobolev Base: mem Lp pure A
-- statement:
--   The Theta Sobolev Base construction uses the mem Lp pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergWordL2Bound.lean#L230-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergWordL2Bound.lean#L230-L257

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThetaSobolevBase
open scoped Classical SchwartzMap ENNReal
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThetaSobolevBase.memLp_pureA (μ : @Measure (κ → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ)
    (f : SInf F κ) {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hg : g ∈ SB _) :
    MemLp (pureA F f g) 2 μ := by sorry
