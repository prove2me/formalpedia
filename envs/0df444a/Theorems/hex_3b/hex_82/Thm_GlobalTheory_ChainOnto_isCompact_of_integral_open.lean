-- Prove2me | Theorems.hex_3b.hex_82.Thm_GlobalTheory_ChainOnto_isCompact_of_integral_open
-- name    : GlobalTheory.ChainOnto.isCompact_of_integral_open
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:36:57.163539+00:00
-- url     : https://prove2.me/theorems/3b82daab-15ed-5ab1-b74e-b8a107512a0a
-- title:
--   Chain Onto: is Compact of integral open
-- statement:
--   The Chain Onto construction uses the is Compact of integral open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCompactFiniteAdelicSubgroupIntegralOpen.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCompactFiniteAdelicSubgroupIntegralOpen.lean#L11-L39

import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactFiniteAdelicSubgroupIntegralOpen
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto

theorem GlobalTheory.ChainOnto.isCompact_of_integral_open (D : D7) (V : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (hΛ : IsSelfDualC V Λ) (K : Subgroup (GA D V)) (hKf : K ≤ GfC V)
    (hKi : ∀ k ∈ K, ∀ v, GlobalTheory.AdelicU.proj D.sp.cm.sig V.gram v k ∈ GlobalTheory.AdelicU.stabLoc D.sp.cm.sig V.gram Λ v)
    (hU : ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧ ∀ k ∈ U, k ∈ GfC V → k ∈ K) :
    IsCompact (K : Set (GA D V)) := by sorry
