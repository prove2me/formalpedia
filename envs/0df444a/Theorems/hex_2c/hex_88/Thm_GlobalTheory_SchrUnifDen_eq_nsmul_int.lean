-- Prove2me | Theorems.hex_2c.hex_88.Thm_GlobalTheory_SchrUnifDen_eq_nsmul_int
-- name    : GlobalTheory.SchrUnifDen.eq_nsmul_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:42:33.863315+00:00
-- url     : https://prove2.me/theorems/2c887539-bd56-5383-ad7b-7c12b2ae943d
-- title:
--   Schr Unif Den: eq nsmul int
-- statement:
--   The Schr Unif Den construction uses the eq nsmul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatCongruenceLevel.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatCongruenceLevel.lean#L17-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixStandardChar
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatCongruenceLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrUnifDen

theorem GlobalTheory.SchrUnifDen.eq_nsmul_int {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (N : ℕ)
    (x : κ → FiniteAdeleRing (𝓞 F) F)
    (hx : ∀ k v, ∃ c ∈ v.adicCompletionIntegers F, x k v = (N : Fv F v) * c) :
    ∃ x' ∈ GlobalTheory.SchADecomp.intP F κ, x = N • x' := by sorry
