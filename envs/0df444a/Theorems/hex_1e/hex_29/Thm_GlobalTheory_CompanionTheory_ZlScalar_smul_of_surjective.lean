-- Prove2me | Theorems.hex_1e.hex_29.Thm_GlobalTheory_CompanionTheory_ZlScalar_smul_of_surjective
-- name    : GlobalTheory.CompanionTheory.ZlScalar.smul_of_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:42:03.144159+00:00
-- url     : https://prove2.me/theorems/1e29229d-c18a-5d57-a488-4efa44445906
-- title:
--   Zl Scalar: smul of surjective
-- statement:
--   The Zl Scalar construction uses the smul of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentRepCentralCharacter.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentRepCentralCharacter.lean#L30-L35

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_50.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterTwistAbsPow
import Definitions.hex_88.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicInductionCentralCharacterProd
import Definitions.hex_4b.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepCentralCharacter
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZlScalar
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ZlScalar.smul_of_surjective {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} {σ : Representation ℂ G W} (f : π.IntertwiningMap σ) (hf : Function.Surjective f)
    (g : G) (C : ℂ) (h : ∀ w, π g w = C • w) (v : W) : σ g v = C • v := by sorry
