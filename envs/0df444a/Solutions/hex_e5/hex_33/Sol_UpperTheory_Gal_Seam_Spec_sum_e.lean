-- Prove2me | solution 1 for UpperTheory.Gal.Seam.Spec.sum_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:43.247092+00:00
-- url     : https://prove2.me/submissions/e16b25b0-7dfb-4f79-b994-dd9a40a8e897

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
namespace UpperTheory.Gal.Seam.Spec
theorem _root_.solution (e : IsoFam K) {M : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm) {n : ℕ}
    (hr : Module.finrank ℚ_[l] (M.V n) = ∑ a ∈ Finset.range (n + 1), Module.finrank K.1 (CrystallineSemistableComparison.HT.Hdg M.q a n))
    (F : Frame (K := K) M.q n) : ∑ a, F.e a = F.d := by
  have h1 : ∀ a : Fin (n + 1), F.e a = Module.finrank K.1 (CrystallineSemistableComparison.HT.Hdg M.q a n) := fun a => by
    rw [Module.finrank_eq_card_basis (hb e hM F a), Fintype.card_fin]
  have h2 : F.d = Module.finrank ℚ_[l] (M.V n) := by
    have := Module.finrank_eq_card_basis F.b
    rw [Fintype.card_fin] at this
    exact this.symm
  rw [h2, hr, Finset.sum_congr rfl (fun a _ => h1 a)]
  exact Fin.sum_univ_eq_sum_range (fun a => Module.finrank K.1 (CrystallineSemistableComparison.HT.Hdg M.q a n)) (n + 1)
end UpperTheory.Gal.Seam.Spec
