-- Prove2me | Theorems.hex_40.hex_2a.Thm_GlobalTheory_EX_adFun_ext
-- name    : GlobalTheory.EX.adFun_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:04.604309+00:00
-- url     : https://prove2.me/theorems/402a38a6-6a82-5f66-b995-d50803553491
-- title:
--   EX: ad Fun ext
-- statement:
--   The EX construction uses the ad Fun ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/JoinEquivEqAtReference.lean#L148-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/JoinEquivEqAtReference.lean#L148-L161

import Mathlib
import Definitions.hex_89.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TupleReadBaseTupleEqFamily
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_cd.hex_77.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JoinEquivEqAtReference
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Forms Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.RecTie
open NumberField IsDedekindDomain Matrix GlobalTheory.BigTop GlobalTheory.Mem.R3 GlobalTheory.Core.Rk.Top
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.EX.adFun_ext {F E ι : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Fintype ι] {σ : E →ₐ[F] E} {n T f : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {bad : Set (HeightOneSpectrum (𝓞 F))} {S : StepLevel F E σ J T f bad} {emb : ι → E →+* ℂ}
    {cl : Type} {y : cl → Formalism.UG.UPts σ J (FiniteAdeleRing (𝓞 F) F)} (hy : Function.Surjective fun c => (Quotient.mk'' (y c) : Cls S))
    {g g'} (hg : g ∈ AdFun S emb) (hg' : g' ∈ AdFun S emb) (h : ∀ c, g (y c) = g' (y c)) : g = g' := by sorry
