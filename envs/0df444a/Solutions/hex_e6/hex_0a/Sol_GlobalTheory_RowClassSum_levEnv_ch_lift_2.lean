-- Prove2me | solution 2 for GlobalTheory.RowClassSum.levEnv_ch_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:30:48.874001+00:00
-- url     : https://prove2.me/submissions/cb08961b-0e04-4688-8840-cf8cd18bac64

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_28.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftTwistsByLevelCharacter
import Theorems.hex_a9.hex_e3.Thm_GlobalTheory_RowClassSum_levEnv_ch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowClassSum
variable {D : D7}
namespace GlobalTheory.RowClassSum
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
    {κ : GA D V} (hq : (finHom V).rangeRestrict κ ∈ (levEnv V β L).Q) :
    (((levEnv V β L).ch ⟨_, hq⟩ : ℂˣ) : ℂ) = levChi V β (flagL L) κ := by
  rw [levEnv_ch]
  rfl
end GlobalTheory.RowClassSum
