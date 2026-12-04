-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volTie_toReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:05:40.295573+00:00
-- url     : https://prove2.me/submissions/912ae460-3a05-4fd1-b450-ec9fd273d157

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hT : VolTie D) (W : HSpace D.host.E) (P Q : ℕ) (hW : W.SigOK)
    (hs : ∀ τ, W.sig τ = (P, Q)) (μ : Measure (HA (AF D.host.F) D.sp.cm.sig W.gram))
    (𝓕 : Set (HA (AF D.host.F) D.sp.cm.sig W.gram)) (hμ : IsVolMeas D W P Q μ)
    (h𝓕 : IsFundamentalDomain (HFinIn (AF D.host.F) D.sp.cm.sig W.gram) 𝓕 μ) :
    (μ 𝓕).toReal = D.vol W := by
  obtain ⟨-, hall⟩ := hT W P Q hW hs
  obtain ⟨-, hF⟩ := hall μ hμ
  rw [hF 𝓕 h𝓕, ENNReal.toReal_ofReal (D.vol_pos W).le]
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
