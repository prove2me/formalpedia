-- Prove2me | solution 1 for GlobalTheory.TwSys.ResidualCompare.good_rows_at_level_of_residual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:32:18.936799+00:00
-- url     : https://prove2.me/submissions/4b842822-38e5-44be-82c1-30ef1d83392f

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_11.hex_c0.Thm_GlobalTheory_TwSys_ResidualCompare_residual_bound_iff_free_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)
namespace GlobalTheory.TwSys.ResidualCompare
theorem _root_.solution (h : ResidualBoundOddPrimes bkP) (i : X.Tw) (hl : nu X i = 0)
    (hg : ∀ s, goodS bkP i s → GalHyp bkP i s) :
    ∃ R n M₀ : ℕ, ∀ M, M₀ ≤ M → AtLevel₂ bkP i {s | goodS bkP i s} R n M :=
  (residual_bound_iff_free_level bkP).1 h i _ hl hg
end GlobalTheory.TwSys.ResidualCompare
