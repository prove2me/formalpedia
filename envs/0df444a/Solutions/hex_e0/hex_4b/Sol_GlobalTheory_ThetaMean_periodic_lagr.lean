-- Prove2me | solution 1 for GlobalTheory.ThetaMean.periodic_lagr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:51:17.154436+00:00
-- url     : https://prove2.me/submissions/43e8a901-b31e-4e0b-aee4-b55641aa8d24

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_30.hex_4b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalZero
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SiegelWeilAnisotropicUnitary
import Theorems.hex_4f.hex_6c.Thm_GlobalTheory_ThetaMean_lagr_add
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_ThetaMean_lagr_rat
import Theorems.hex_68.hex_47.Thm_GlobalTheory_ThetaMean_symplOH_lagr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ThetaMean
variable {D : D7} {A B : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {χ χ' : (AE D)ˣ →* Circle}
variable {f : WO (dblSp A) B → ℂ} {μ μ' : Measure (WO A B)} {𝓨 𝓨' : Set (WO A B)}
  {ω : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)}
namespace GlobalTheory.ThetaMean
theorem _root_.solution (hf : IsThetaFunO ψ (dblSp A) B f) :
    ∀ γ ∈ ratMx D B.rank A.rank, ∀ z, f (lagr A B (γ + z)) = f (lagr A B z) := by
  rintro _ ⟨γ, rfl⟩ z
  change f (lagr A B (rat γ + z)) = _
  rw [lagr_add, lagr_rat, hf.quasi, ← lagr_rat, symplOH_lagr, neg_zero, AddChar.map_zero_eq_one, one_mul]
end GlobalTheory.ThetaMean
