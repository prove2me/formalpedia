-- Prove2me | solution 1 for GlobalTheory.GenericDetect.eq_zero_of_off_meagre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:31.524122+00:00
-- url     : https://prove2.me/submissions/891650a0-c9b4-462d-b20e-8027f5b45a19

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_be.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHoldStatement
import Definitions.hex_54.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIdempotentWeightZeroSectionOfComponentStatement
import Definitions.hex_51.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionEqZeroOfGenericFramedPointValues
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_27.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagreStatement
import Definitions.hex_88.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvCEqZeroIffRdUEqZero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.GenericDetect
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.GenericDetect
theorem _root_.solution {V : Type} [TopologicalSpace V] [BaireSpace V] {D : Set V} (hD : IsOpen D)
    {S : ℕ → Set V} (hS : ∀ n, IsClosed (S n) ∧ interior (S n) = ∅) {g : V → ℂ} (hg : ContinuousOn g D)
    (h0 : ∀ x ∈ D, (∀ n, x ∉ S n) → g x = 0) : ∀ x ∈ D, g x = 0 := by
  have hd : Dense (⋂ n, (S n)ᶜ) :=
    dense_iInter_of_isOpen (fun n => (hS n).1.isOpen_compl) fun n => interior_eq_empty_iff_dense_compl.1 (hS n).2
  intro x hx
  by_contra hne
  have ho : IsOpen (D ∩ g ⁻¹' {0}ᶜ) := hg.isOpen_inter_preimage hD isOpen_compl_singleton
  obtain ⟨y, hy, hy'⟩ := hd.inter_open_nonempty _ ho ⟨x, hx, hne⟩
  exact hy.2 (h0 y hy.1 (Set.mem_iInter.1 hy'))
end GlobalTheory.GenericDetect
