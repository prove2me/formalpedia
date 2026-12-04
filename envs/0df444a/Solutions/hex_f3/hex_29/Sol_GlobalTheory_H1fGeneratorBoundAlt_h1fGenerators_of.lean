-- Prove2me | solution 1 for GlobalTheory.H1fGeneratorBoundAlt.h1fGenerators_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:10.949985+00:00
-- url     : https://prove2.me/submissions/9ee9be66-02b6-4759-913d-3ef02579d769

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_25.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlochKatoGeneratorBound
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_H1fGeneratorsBis
import Definitions.hex_8c.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTer
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Theorems.hex_8c.hex_0d.Thm_GlobalTheory_H1fGeneratorBoundAlt_h1fGeneratorsAt_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorBoundAlt
open Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.IndefiniteRowSideFullHecke.GaloisLatticeModuleActions TensorProduct
namespace GlobalTheory.H1fGeneratorBoundAlt
theorem _root_.solution (hBK : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l), BlochKatoAt P)
    (hfin : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l), TateFiniteAt P)
    (hdR : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l), DeRhamLeAt P) : H1fGeneratorBoundAlt :=
  fun l _ P => h1fGeneratorsAt_of P (hBK l P) (hfin l P) (hdR l P)
end GlobalTheory.H1fGeneratorBoundAlt
