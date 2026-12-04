-- Prove2me | solution 1 for GlobalTheory.LatHalfInt.idem_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:34:05.474652+00:00
-- url     : https://prove2.me/submissions/d9ebf6bc-614a-434d-9d8f-e1655fb986a8

import Mathlib
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_78.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDenNotMemOfCountEqZero
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatricesIntegralOfMemCompletedLattice
import Theorems.hex_aa.hex_b3.Thm_GlobalTheory_LatHalfInt_toEAf_mem_of_finPart
import Theorems.hex_41.hex_29.Thm_GlobalTheory_LatHalfInt_idemAt_mul_mem
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open Classical
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LatHalfInt
variable {D : D7}
namespace GlobalTheory.LatHalfInt
theorem _root_.solution {R : Finset (Pl D.host.E)} (hR : PlacesOK ∅ R) {a : D.host.E} (ha : a ∈ D.host.AA) :
    toEAf D (idem R) * eToEAf D a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
  have e1 : toEAf D (idem R) * eToEAf D a = toEAf D (idem R * incA D a) := by rw [RingHom.map_mul]; rfl
  rw [e1]
  apply toEAf_mem_of_finPart
  unfold idem
  rw [Finset.sum_mul, map_sum]
  refine sum_mem fun PP hPP => ?_
  obtain ⟨P, -, hRP, e, ⟨es, hes, -⟩, -⟩ := hR.split
  have hex : ∃ e, Formalism.L2.NTheta.IsIdemAt e PP := ⟨es PP, hes PP (hRP hPP)⟩
  have hat : Formalism.L2.NTheta.IsIdemAt (idemAt PP) PP := Classical.epsilon_spec hex
  exact idemAt_mul_mem hat (hR.prime PP (Or.inr hPP) PP (Or.inl rfl)) ha
end GlobalTheory.LatHalfInt
