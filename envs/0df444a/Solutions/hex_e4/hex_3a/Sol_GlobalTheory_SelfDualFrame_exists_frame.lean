-- Prove2me | solution 1 for GlobalTheory.SelfDualFrame.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:19:42.953217+00:00
-- url     : https://prove2.me/submissions/c7b1a272-3228-42c7-8266-5863317f7c87

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsFrameCm
import Theorems.hex_f8.hex_67.Thm_GlobalTheory_SelfDualFrame_exists_frame_cm
import Theorems.hex_a9.hex_4d.Thm_Formalism_BasicNotions_Spaces_baseGram_isHermitian
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_a0.hex_fd.Thm_GlobalTheory_OverCompare_gram_matrix_det_unit
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelfDualFrame
namespace GlobalTheory.SelfDualFrame
theorem _root_.solution : ∀ (D : D7) (N : Submodule (𝓞 D.host.E) (Fin D.R.k → D.host.E)) (v : HeightOneSpectrum (𝓞 D.host.F)), letI := D.host.cmStar; GlobalTheory.IndefiniteRowSideFullHecke.SelfDualStabiliserIndex.IsSelfDualLat (D.sp.cm.sig : D.host.E →+* D.host.E) D.sp.gram0 N → ∃ b : GL (Fin D.R.k) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F), cT (Formalism.UG.sigR D.sp.cm.sig (v.adicCompletion D.host.F)) b.1 * D.sp.gram0.map (inclE (F := D.host.F) (v.adicCompletion D.host.F)) * b.1 = 1 ∧ ∀ x, x ∈ latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v) N ↔ ∀ i, ((b⁻¹).1 *ᵥ x) i ∈ intV D.host.E v := by
  intro D N v hN
  letI := D.host.cmStar
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  exact exists_frame_cm v D.sp.cm D.sp.gram0 D.sp.baseGram_isHermitian
    (GlobalTheory.OverCompare.gram_matrix_det_unit D.sp) N hN
end GlobalTheory.SelfDualFrame
