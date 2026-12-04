-- Prove2me | solution 1 for GlobalTheory.UnipVol.unipotent_level_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:10:41.324578+00:00
-- url     : https://prove2.me/submissions/86729fc3-08df-499c-90d1-232e41985806

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_UnipVol_nil_Ufl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol
variable {k : Type} [CommRing k] {n c : ℕ}
namespace GlobalTheory.UnipVol
theorem _root_.solution {g : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hg : g ∈ Loc.N1 k n c) :
    (T (k := k) _ g - 1) ^ (c + 1) = 0 := by
  exact LinearMap.ext fun v => nil_Ufl hg c v fun l hl => absurd l.2 hl
end GlobalTheory.UnipVol
