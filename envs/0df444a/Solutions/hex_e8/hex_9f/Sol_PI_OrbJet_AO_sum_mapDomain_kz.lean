-- Prove2me | solution 1 for PI.OrbJet.AO.sum_mapDomain_kz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:22.087533+00:00
-- url     : https://prove2.me/submissions/f4f7538e-6458-4fc5-8a27-67dd58f95293

import Definitions.hex_fc.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ConstantCoeffZeroOfBoundTwo
import Definitions.hex_2c.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdRenameExpJetSeries
import Theorems.hex_91.hex_a5.Thm_PI_OrbJet_OJ_pEmb_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet.OJ
variable {p : ℕ} [Fact p.Prime]
namespace PI.OrbJet.AO
theorem _root_.solution (D : D7) {N0 N1 : ℕ} (k : Pl D × Fin N0 × Fin N1 →₀ ℕ) :
    ∑ z, Finsupp.mapDomain (pEmb (ptE D z) (Fin N0 × Fin N1)) (kz D z k) = k := by
  ext ⟨z0, w⟩
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single z0]
  · have h : ((z0, w) : Pl D × Fin N0 × Fin N1) =
        pEmb (ptE D z0) (Fin N0 × Fin N1) ((0 : ZMod 1), w) := rfl
    rw [h, Finsupp.mapDomain_apply (pEmb (ptE D z0) _).injective]
    rfl
  · intro z _ hz
    apply Finsupp.mapDomain_notin_range
    rintro ⟨⟨a, w'⟩, h⟩
    rw [pEmb_apply] at h
    exact hz (congrArg Prod.fst h)
  · intro h
    exact absurd (Finset.mem_univ z0) h
end PI.OrbJet.AO
