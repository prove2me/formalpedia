-- Prove2me | Theorems.hex_24.hex_3b.Thm_GlobalTheory_CompanionTheory_HeckeNilp_conj_mem_Km
-- name    : GlobalTheory.CompanionTheory.HeckeNilp.conj_mem_Km
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:46:29.004207+00:00
-- url     : https://prove2.me/theorems/243b46de-5054-597e-b108-d01a523c1af2
-- title:
--   Hecke Nilp: conj mem Km
-- statement:
--   The Hecke Nilp construction uses the conj mem Km property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorJacquetEigenLeft.lean#L253-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorJacquetEigenLeft.lean#L253-L276

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_90.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorsCommuteOnFixed
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOpenOhat
import Definitions.hex_a1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeNilp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ} (d : Fin 2 → ℕ) (hd : ∑ a, d a = N)

theorem GlobalTheory.CompanionTheory.HeckeNilp.conj_mem_Km {m r : ℕ} (hmr : m ≤ r) (x : GL (Fin N) k)
    (hx : x ∈ unipRad k (stdBlocks d hd))
    (hi : ∀ i j, (x : Matrix (Fin N) (Fin N) k) i j * ((Zls.unif k : 𝒪[k]) : k) ^ (r - m) ∈ 𝒪[k])
    (hi' : ∀ i j, ((x⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j *
      ((Zls.unif k : 𝒪[k]) : k) ^ (r - m) ∈ 𝒪[k]) :
    Zls.diagPow k N (r • Zls.omegaVec N (d 0)) * x *
      (Zls.diagPow k N (r • Zls.omegaVec N (d 0)))⁻¹ ∈ Zls.Km k N m := by sorry
