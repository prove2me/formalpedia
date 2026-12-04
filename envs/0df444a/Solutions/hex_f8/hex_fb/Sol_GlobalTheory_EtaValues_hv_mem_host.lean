-- Prove2me | solution 1 for GlobalTheory.EtaValues.hv_mem_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:13:54.841028+00:00
-- url     : https://prove2.me/submissions/8de71db6-8fbf-43c5-8871-b284a536bb1b

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Definitions.hex_35.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HvMemOfInert
import Theorems.hex_b7.hex_97.Thm_GlobalTheory_EtaValues_hv_mem
import Theorems.hex_71.hex_93.Thm_GlobalTheory_EtaValues_hv_mem_of_inert
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_3a.hex_b4.Thm_GlobalTheory_EtaEulerProduct_inert_or_split
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_20.hex_c7.Thm_GlobalTheory_RationalValues_conjP_conjP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
open GlobalTheory GlobalTheory.EtaValues
open Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.EtaValues
theorem _root_.solution (D : D7) (χ : Formalism.L2.Host.HChar D.host.E) (hχ : Formalism.L2.Host.IsEtaT D.host χ) (T : Finset (Pl D.host.E))
    (hT : ∀ v, Bridge.SplitOff v (T : Set (Pl D.host.E)) → hv χ v ∈ D.what₂.embLL.fieldRange) (P : Pl D.host.E) :
    hv χ P ∈ D.what₂.embLL.fieldRange := by
  classical
  obtain ⟨c, -, hcm, ho, -⟩ := GlobalTheory.Mem.HostCM.host_cm D.R D.host
  refine hv_mem hcm.cplx _ hcm.bij χ hχ.unr hχ.inf D.what₂.embLL.fieldRange (fun g x => ⟨D.embE (D.host.sigmaOf g x),
    DFunLike.congr_fun D.embE_φ₀ (D.host.sigmaOf g x)⟩) (T ∪ T.image conjPrime₂) (fun v hv' => ?_) P
  by_cases hc : Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) v.asIdeal = v.asIdeal
  · have hm : v.asIdeal ∈ (v.under (𝓞 D.host.F)).asIdeal.primesOver (𝓞 D.host.E) := ⟨v.isPrime, ⟨rfl⟩⟩
    rcases GlobalTheory.EtaEulerProduct.inert_or_split (σ := D.sp.cm.sig)
      ⟨D.sp.cm.totReal, D.sp.cm.cmUnram.1, D.sp.cm.deg2, fun τ x => D.sp.cm.cmUnram.2.1 τ x⟩ (fun _ => rfl)
      D.sp.cm.cmUnram (v.under (𝓞 D.host.F)) with ⟨-, h1, h2⟩ | ⟨-, -, h2⟩
    · exact hv_mem_of_inert χ hχ.res (hχ.unr v) (ho v) h1 (h2 _ hm).2 _
    · exact absurd hc (h2 _ hm).1
  · exact hT v ⟨hc, fun h => hv' (Finset.mem_union_left _ h), fun w hw h => hv' (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨w, hw, by rw [show w = conjPrime₂ v from HeightOneSpectrum.ext (h.trans (conjIdeal_asIdeal v)),
        GlobalTheory.RationalValues.conjP_conjP]⟩))⟩
end GlobalTheory.EtaValues
