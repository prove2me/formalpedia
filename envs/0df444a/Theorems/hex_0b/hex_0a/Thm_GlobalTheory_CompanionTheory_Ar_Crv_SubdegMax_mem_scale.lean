-- Prove2me | Theorems.hex_0b.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubdegMax_mem_scale
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax.mem_scale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:55:40.630034+00:00
-- url     : https://prove2.me/theorems/0b0a9f72-0f2d-58d2-bff1-98134780886b
-- title:
--   Subdeg Max: mem scale
-- statement:
--   The Subdeg Max construction uses the mem scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SubDegreeBotAndMaxExists.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SubDegreeBotAndMaxExists.lean#L31-L32

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_87.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeMonoLatticeLeStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_38.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeNonposTrivialLatticeStatement
import Definitions.hex_c6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax.mem_scale (L : C.I → AddSubgroup V) (c : C.I → Kˣ) (i : C.I) (x : V) :
    x ∈ scale C L c i ↔ (((c i)⁻¹ : Kˣ) : K) • x ∈ L i := by sorry
