-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.gamStd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:42:49.80927+00:00
-- url     : https://prove2.me/submissions/5ec5cee4-4833-4723-8c04-e9d1f27639ff

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_07.hex_3b.Thm_Formalism_MainNotions_N_KLat_vStd_apply
import Theorems.hex_3c.hex_8f.Thm_Formalism_MainNotions_N_KLat_uStd_mk
import Theorems.hex_93.hex_60.Thm_Formalism_MainNotions_N_KLat_gamStd_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (t : n → O) (m : n → KO O) :
    gamStd t m = pairKO (pairStd (O := O) (n := n)) (latT (O := O) (n := n)) (uStd m) (vStd t) := by
  obtain ⟨x, rfl⟩ : ∃ x : n → FractionRing O, (fun a => toKO O (x a)) = m :=
    ⟨fun a => (Submodule.Quotient.mk_surjective _ (m a)).choose,
      funext fun a => (Submodule.Quotient.mk_surjective _ (m a)).choose_spec⟩
  rw [uStd_mk, gamStd_apply]
  simp only [pairKO, Submodule.liftQ_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
    Submodule.subtype_apply, pairStd_apply, dotProduct, vStd_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, Algebra.smul_def, mul_comm]
end Formalism.MainNotions.N.KLat
