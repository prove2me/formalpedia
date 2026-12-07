-- Prove2me | solution 2 for UpperTheory.Gal.Seam.Spec.sigma_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:59:38.173004+00:00
-- url     : https://prove2.me/submissions/63496cea-a501-4c36-a1c6-767a11612947

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}
theorem solution (g : Formalism.BasicNotions.Loc.GQ l) (y : ℂ_[l]) : GaloisFrobeniusFixed.σC g y = Formalism.Per.σC g y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
