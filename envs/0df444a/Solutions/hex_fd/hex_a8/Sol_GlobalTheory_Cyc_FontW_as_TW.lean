-- Prove2me | solution 1 for GlobalTheory.Cyc.FontW.as_TW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:01:39.479067+00:00
-- url     : https://prove2.me/submissions/797bc50c-4f42-4d6c-b9a7-b22c18b00ef2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubMulSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_37.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeNhds
import Theorems.hex_43.hex_67.Thm_GlobalTheory_Cyc_FontW_as_two
import Theorems.hex_6a.hex_51.Thm_GlobalTheory_Cyc_FontW_free_OL
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_Cyc_TraceTilt_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FontW
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.FontW
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] (LL : FinExt l)
    (T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)) : (∀ y, ∃ b, TWmap (φRW LL) T b - b = y) ∧
    ∀ b, TWmap (φRW LL) T b = b → ∃ t : ↥T.L.T, b = (1 : RW LL) ⊗ₜ[↥(OL LL)] t :=
  haveI := T.L.free
  haveI := free_OL LL
  as_two (O := ↥(OL LL)) (P := ↥T.L.T) (frobW l) (GlobalTheory.ArtinSchreierWitt.main l).1
    (GlobalTheory.ArtinSchreierWitt.main l).2.1
end GlobalTheory.Cyc.FontW
