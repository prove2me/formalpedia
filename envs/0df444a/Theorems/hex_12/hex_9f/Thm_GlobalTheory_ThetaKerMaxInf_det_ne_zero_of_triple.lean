-- Prove2me | Theorems.hex_12.hex_9f.Thm_GlobalTheory_ThetaKerMaxInf_det_ne_zero_of_triple
-- name    : GlobalTheory.ThetaKerMaxInf.det_ne_zero_of_triple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:30:50.217289+00:00
-- url     : https://prove2.me/theorems/129f15f5-815b-5895-939f-836cf0e2486c
-- title:
--   Theta Ker Max Inf: det ne zero of triple
-- statement:
--   The Theta Ker Max Inf construction uses the det ne zero of triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperThetaSubmoduleInKernel.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperThetaSubmoduleInKernel.lean#L116-L128

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_71.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaIdentityStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperThetaSubmoduleInKernel
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaKerMaxInf

theorem GlobalTheory.ThetaKerMaxInf.det_ne_zero_of_triple {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
    {om' : Rep σ G.V' G.W} (h : IsTriple B G X om om') : G.V.J.det ≠ 0 ∧ G.W.J.det ≠ 0 := by sorry
