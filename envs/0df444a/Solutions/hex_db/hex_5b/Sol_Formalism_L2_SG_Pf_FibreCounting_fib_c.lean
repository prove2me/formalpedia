-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.fib_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:31:29.830042+00:00
-- url     : https://prove2.me/submissions/9bf0932d-405e-4912-b766-861b9a548056

import Mathlib
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Theorems.hex_ea.hex_5a.Thm_Formalism_L2_SG_Pf_FibreCounting_gmap_congr
import Theorems.hex_41.hex_27.Thm_Formalism_L2_SG_Pf_FibreCounting_fib_dec
import Theorems.hex_63.hex_c1.Thm_P2M_Formalism_L2_SG_Pf_FibreCounting_lam__eq_5f005e5427e5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {s₀ s : TT Y u u'} (h : s₀.toTerm = s.toTerm) :
    ∃ c : (VS D).V ≃ₗ[D.host.E] (VS D).V, c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ Formalism.HermitianLatticesTheory.gmap c s₀.lam' = s₀.lam' ∧
      (∀ a, c ((X.Fu u').fvec a) = (X.Fu u').fvec a) ∧
      ∃ n ∈ NLam s₀.lam (lf D (X.Fu u)), ∃ ν ∈ NLam s₀.lam' (lf D (X.Fu u')), s.lin = n * s₀.lin * ν * c := by
  obtain ⟨-, n, hn, ν, hν, c, hc, hg, hfix, he⟩ := fib_dec h
  exact ⟨c, hc, gmap_congr hg (lam'_eq h).symm, hfix, n, hn, ν, hν, he⟩
end Formalism.L2.SG.Pf.FibreCounting
