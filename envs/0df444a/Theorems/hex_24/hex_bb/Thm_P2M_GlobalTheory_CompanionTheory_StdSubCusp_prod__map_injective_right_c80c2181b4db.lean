-- Prove2me | Theorems.hex_24.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_StdSubCusp_prod__map_injective_right_c80c2181b4db
-- name    : P2M_GlobalTheory_CompanionTheory_StdSubCusp_prod__map_injective_right_c80c2181b4db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:39:02.157594+00:00
-- url     : https://prove2.me/theorems/24bb80c8-ec13-59ac-96e2-a90d21cf94a4
-- title:
--   P2 M Global Theory Companion Theory Std Sub Cusp prod  map injective right c80c2181b4db: P2 M Global Theory Companion Theory Std Sub Cusp prod  map injective right c80c2181b4db
-- statement:
--   The P2 M Global Theory Companion Theory Std Sub Cusp prod  map injective right c80c2181b4db construction uses the P2 M Global Theory Companion Theory Std Sub Cusp prod  map injective right c80c2181b4db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardModuleSubGeneric.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardModuleSubGeneric.lean#L43-L52

import Mathlib
import Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_a4.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatenatedJacquetMultiplicityFactorization
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
import Definitions.hex_4c.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubSegmentProduct
import Definitions.hex_59.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusReciprocityNonzero
import Definitions.hex_44.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdMapInjective
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_4e.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardModuleSubGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents Zc Zc.Seg GlobalTheory.BZSeg
open GlobalTheory.Parabolic (Embeds)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdSubCusp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_StdSubCusp_prod__map_injective_right_c80c2181b4db {r t : ℕ} {U W W' : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (σ : Representation ℂ (GL (Fin r) k) U) {ρ : Representation ℂ (GL (Fin t) k) W}
    {ρ' : Representation ℂ (GL (Fin t) k) W'} (g : ρ.IntertwiningMap ρ') (hg : Function.Injective g) :
    ∃ F : (prod₂ σ ρ).IntertwiningMap (prod₂ σ ρ'), Function.Injective F := by sorry

alias «GlobalTheory».«CompanionTheory».«StdSubCusp».«prod₂_map_injective_right» := P2M_GlobalTheory_CompanionTheory_StdSubCusp_prod__map_injective_right_c80c2181b4db
