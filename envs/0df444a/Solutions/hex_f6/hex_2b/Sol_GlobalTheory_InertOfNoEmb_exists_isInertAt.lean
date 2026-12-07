-- Prove2me | solution 1 for GlobalTheory.InertOfNoEmb.exists_isInertAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:18:05.302377+00:00
-- url     : https://prove2.me/submissions/a932e919-3652-439e-a85f-306096d1f0f0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_35.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPrimeNonsplitPlace
import Theorems.hex_c8.hex_1d.Thm_GlobalTheory_LFun_InertChart_isSplit_or_isInertAt
import Theorems.hex_6c.hex_0c.Thm_GlobalTheory_LFun_SplitChart_exists_splitPrime_eq
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.InertOfNoEmb
namespace GlobalTheory.InertOfNoEmb
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → Algebra.Unramified (𝓞 F) (𝓞 E) → ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) →
    ∃ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v ∧ Formalism.UG.IsInertAt F E v w := by
  intro F E _ _ _ _ _ σ hc hu v hv
  have hU : Formalism.MainNotions.SchurIrreducible.IsUnram (E := E) v := by
    intro P _
    rw [Ideal.ramificationIdx_eq_one_iff]
    infer_instance
  rcases GlobalTheory.LFun.InertChart.isSplit_or_isInertAt hU with hs | ⟨w, hw⟩
  · obtain ⟨P, Q, hne, hP, hQ⟩ := hs
    obtain ⟨τ, _⟩ := GlobalTheory.LFun.SplitChart.exists_splitPrime_eq hc ⟨P, Q, hne, hP, hQ⟩ (w := P)
      (HeightOneSpectrum.ext hP)
    exact hv.elim τ
  · exact ⟨w, (GlobalTheory.LFun.InertChart.under_eq_iff hw w).2 rfl, hw⟩
end GlobalTheory.InertOfNoEmb
