-- Prove2me | solution 1 for PI.OrbJet.AU.subst_Pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:12:05.55001+00:00
-- url     : https://prove2.me/submissions/b38b5b45-975f-4146-860b-82e45e212c12

import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
import Definitions.hex_c7.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ConstantCoeffZeroOfBoundGeneral
import Theorems.hex_12.hex_69.Thm_PI_OrbJet_AU_E_eq
import Theorems.hex_ee.hex_57.Thm_PI_OrbJet_AU_isTri_jet
import Theorems.hex_a3.hex_6b.Thm_PI_OrbJet_AU_isTri_log
import Theorems.hex_ef.hex_58.Thm_PI_OrbJet_AU_mono_eq
import Theorems.hex_d9.hex_46.Thm_PI_OrbJet_AU_subst_rename
import Theorems.hex_32.hex_05.Thm_PI_OrbShared_Tri_IsTri_constantCoeff
import Theorems.hex_cf.hex_45.Thm_PI_OrbShared_Tri_IsTri_hasSubst
import Theorems.hex_01.hex_0a.Thm_PI_OrbShared_Tri_subst_sol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ
variable (D : D7) (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution {N0 N1 : ℕ} (ep : ℂ_[p]) (hep : ep ≠ 0) {R : Finset (Pl D)} (hR : IsReps D p R)
    (sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p])
    (hcc : ∀ r ∈ R, constantCoeff (be r) = 0) (m : Pl D × Fin N0 × Fin N1 →₀ ℕ) :
    subst (fun v : Pl D × Fin N0 × Fin N1 => C ep * logPl D p v) (Pm D p N0 N1 ep R sg be m) =
      monomial m 1 * subst (logPl D p (β := Fin N0 × Fin N1)) (OJ.expS ℂ_[p] (beAll D p R sg be)) := by
  have hG := (isTri_log D p (β := Fin N0 × Fin N1) ep).hasSubst
  rw [Pm, ← coe_substAlgHom hG, map_prod, E_eq D p R sg be hcc, mono_eq D p hR m, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [coe_substAlgHom, subst_rename, Fk, Tri.subst_sol hep (isTri_jet p (nP D p) ep), map_mul]
end PI.OrbJet.AU
