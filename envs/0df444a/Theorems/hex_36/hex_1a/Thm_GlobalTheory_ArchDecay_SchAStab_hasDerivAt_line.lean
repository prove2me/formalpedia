-- Prove2me | Theorems.hex_36.hex_1a.Thm_GlobalTheory_ArchDecay_SchAStab_hasDerivAt_line
-- name    : GlobalTheory.ArchDecay.SchAStab.hasDerivAt_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:06.822114+00:00
-- url     : https://prove2.me/theorems/361abf83-da6c-51a1-9e00-329f2711520e
-- title:
--   Sch AStab: has Deriv At line
-- statement:
--   The Sch AStab construction uses the has Deriv At line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanDecayOperatorApplyMemAdelicSchwartz.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanDecayOperatorApplyMemAdelicSchwartz.lean#L31-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanDecayOperatorApplyMemAdelicSchwartz
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_f5.hex_dc.Thm_GlobalTheory_WeilVacMove_hasDerivAt_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay LineDeriv
open GlobalTheory GlobalTheory.ArchDecay GlobalTheory.ArchDecay.SchAStab
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ArchDecay.SchAStab.hasDerivAt_line (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ)
    (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (x : κ → AF F) (v : κ → mixedEmbedding.mixedSpace F) :
    HasDerivAt (fun t : ℝ => pureA F f g (x + fun i => infAd F (t • v i)))
      (fderiv ℝ f (arch F x) v * g (fun i => (x i).2)) 0 := by sorry
