-- Prove2me | Theorems.hex_36.hex_21.Thm_GlobalTheory_TamOne_coe_intLocIncl
-- name    : GlobalTheory.TamOne.coe_intLocIncl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:59:06.457278+00:00
-- url     : https://prove2.me/theorems/3621a0a8-3c77-5431-9c1d-d78d58bc808a
-- title:
--   Tam One: coe int Loc Incl
-- statement:
--   The Tam One construction uses the coe int Loc Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntLocConjIntLocConj.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntLocConjIntLocConj.lean#L22-L23

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix GlobalTheory.AdelicU
open scoped TensorProduct
open GlobalTheory GlobalTheory.TamOne
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TamOne.coe_intLocIncl (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 E) :
    ((intLocIncl v x : intLoc F E v) : Fv F v ⊗[F] E) = (1 : Fv F v) ⊗ₜ[F] (x : E) := by sorry
