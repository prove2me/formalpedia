-- Prove2me | Theorems.hex_03.hex_2a.Thm_GlobalTheory_HeckeInfExp_finite_bad
-- name    : GlobalTheory.HeckeInfExp.finite_bad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:46:41.010174+00:00
-- url     : https://prove2.me/theorems/032a3cad-9026-5969-aeda-1c2fdb8aeb3a
-- title:
--   Hecke Inf Exp: finite bad
-- statement:
--   The Hecke Inf Exp construction uses the finite bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TendstoInfMulProd.lean#L29-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TendstoInfMulProd.lean#L29-L54

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeInfExp

theorem GlobalTheory.HeckeInfExp.finite_bad {L : Type} [Field L] [NumberField L] (k : Lˣ) (N : ℕ) (hN : 0 < N) :
    {P : HeightOneSpectrum (𝓞 L) | ¬ (P.valuation L (k : L) = 1 ∧ (N : 𝓞 L) ∉ P.asIdeal)}.Finite := by sorry
