-- Prove2me | solution 1 for GlobalTheory.AnisotropicResidueNonvanishing.witt_spherical_section_left_invariant_rational_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:08.391595+00:00
-- url     : https://prove2.me/submissions/b1d4dfe7-1785-4352-ab35-57d091702fc7

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_bc.hex_ae.Def_Development_AbelianVarietyTheory_Counterexamples_AnisotropicRankZero_WittSphericalSectionLeftInvariantRationalParabol
import Theorems.hex_17.hex_ea.Thm_GlobalTheory_AnisotropicResidueNonvanishing_isIwasawa
import Theorems.hex_a4.hex_20.Thm_GlobalTheory_AnisotropicResidueNonvanishing_absDet_rat
import Theorems.hex_39.hex_12.Thm_GlobalTheory_Doubling_IsIwasawa_iwAbs_left
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_RegSW_HasIw_isIwasawa
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisotropicResidueNonvanishing
variable {D : D7} {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)
namespace GlobalTheory.AnisotropicResidueNonvanishing
theorem _root_.solution (l : Lvl V) (hl : l.Good) (h : HasIw d l.K) (s : ℂ) :
    LeftInv (stab d ⊓ GQ V) (sphericalSectionIwasawa d l.K s) := by
  have hI : IsIwasawa (absDet d) l.K := isIwasawa d l hl h
  intro γ hγ g
  have hγ' := Subgroup.mem_inf.1 hγ
  have e : iwAbs (absDet d) l.K (((⟨γ, hγ'.1⟩ : stab d) : GA D V) * g) = iwAbs (absDet d) l.K g := by
    rw [hI.iwAbs_left, absDet_rat d _ hγ'.2, one_mul]
  show npow (iwAbs (absDet d) l.K (γ * g)) _ = npow (iwAbs (absDet d) l.K g) _
  exact congrArg (fun t => npow t (s + (rhoH V r : ℂ))) e
end GlobalTheory.AnisotropicResidueNonvanishing
