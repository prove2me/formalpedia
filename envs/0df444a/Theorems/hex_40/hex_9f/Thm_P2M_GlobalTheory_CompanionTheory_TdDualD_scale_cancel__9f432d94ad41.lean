-- Prove2me | Theorems.hex_40.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_TdDualD_scale_cancel__9f432d94ad41
-- name    : P2M_GlobalTheory_CompanionTheory_TdDualD_scale_cancel__9f432d94ad41
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:10.678132+00:00
-- url     : https://prove2.me/theorems/409fc081-9a67-5384-98ad-128af18e249a
-- title:
--   P2 M Global Theory Companion Theory Td Dual D scale cancel  9f432d94ad41: P2 M Global Theory Companion Theory Td Dual D scale cancel  9f432d94ad41
-- statement:
--   The P2 M Global Theory Companion Theory Td Dual D scale cancel  9f432d94ad41 construction uses the P2 M Global Theory Companion Theory Td Dual D scale cancel  9f432d94ad41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualDOfDualQ.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualDOfDualQ.lean#L67-L70

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteSpanAlgebraMapOfFreeFinite
import Definitions.hex_41.hex_13.Def_ReciprocityTheory_ClassFieldTheory_PadicCompatibleSequences_ExistsPadicIntOfCompatibleSeq
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TdDualD
variable {G : Type} [Group G] [TopologicalSpace G]
    {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V V' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}

theorem P2M_GlobalTheory_CompanionTheory_TdDualD_scale_cancel__9f432d94ad41 {ϖ : O} (hϖ : algebraMap O LL ϖ ≠ 0) (r : ℕ) (v : V) :
    ϖ ^ r • (((algebraMap O LL ϖ)⁻¹ ^ r) • v) = v := by sorry

alias «GlobalTheory».«CompanionTheory».«TdDualD».«scale_cancel'» := P2M_GlobalTheory_CompanionTheory_TdDualD_scale_cancel__9f432d94ad41
