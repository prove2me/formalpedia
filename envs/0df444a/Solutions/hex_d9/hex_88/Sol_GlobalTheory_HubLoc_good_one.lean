-- Prove2me | solution 1 for GlobalTheory.HubLoc.good_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:24:06.359926+00:00
-- url     : https://prove2.me/submissions/a312c016-401a-4071-91c0-d04e41d0e04c

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_f7.hex_0f.Thm_GlobalTheory_HubLoc_Ks_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module NumberField IsDedekindDomain Formalism.MainNotions
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HubLoc
theorem _root_.solution {K LL : FinExt l} {s : ℕ} (h : Good K s LL) (h2 : l ≠ 2) (hK : K.1 ≤ Ks K 1) :
    Good K 1 LL := by
  refine ⟨le_rfl, fun e => absurd e h2, hK, fun τ x => ?_⟩
  have e := h.2.2.2 ((τ.liftNormal (Om l)).comp (Ks K s).val) ⟨x.1, Ks_mono K h.1 x.2⟩
  have e2 : τ.liftNormal (Om l) (algebraMap ↥(Ks K 1) (Om l) x) = algebraMap (Om l) (Om l) (τ x) :=
    AlgHom.liftNormal_commutes τ (Om l) x
  have e3 : ((τ.liftNormal (Om l)).comp (Ks K s).val) ⟨x.1, Ks_mono K h.1 x.2⟩ = τ x := e2
  rwa [e3] at e
end GlobalTheory.HubLoc
